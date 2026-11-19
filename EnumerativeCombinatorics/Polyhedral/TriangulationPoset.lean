/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Polyhedral.PointedCone
public import EnumerativeCombinatorics.IncidenceAlgebra.MoebiusComputation
public import EnumerativeCombinatorics.Poset.Graded
public import EnumerativeCombinatorics.Polyhedral.SolutionMonoid

/-!
# Triangulations of pointed cones and the poset `Γ̂` (Section 4.5, pp. 550-551)

## Simplicial cones and the poset `Γ̂`: auxiliary lemmas

Facts about the simplicial cone `hull S` spanned by a finite linearly independent set `S`: its
dimension is `#S`, inclusion of the subcones `hull P`, `P ⊆ S`, is inclusion of the sets `P`, and
every proper face lies in a face of one more dimension. Also the order of `Γ̂` on its finite part.

## The poset of a triangulation (Section 4.5, pp. 550-551)

For a triangulation `Γ` of a pointed polyhedral cone `C`, the poset `Γ̂` (the faces of `Γ` with a
`1̂` adjoined) is graded of rank `dim C + 1`, and its Möbius function is given by Lemma 4.5.2.

The book takes `Γ` with the extreme rays of `C` as its `1`-faces (Lemma 4.5.1); the results hold
for every triangulation, and are stated so.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section TriangHatGrading

open PointedCone

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V]
  [Module 𝕜 V]

/-- The linear span of the cone hull of `s` is the linear span of `s`. -/
theorem span_hull (s : Set V) :
    Submodule.span 𝕜 (hull 𝕜 s : Set V) = Submodule.span 𝕜 s :=
  Submodule.span_span_of_tower _ _ s

/-- The cone spanned by a finite linearly independent set `S` has dimension `#S`. -/
theorem coneDim_hull {S : Finset V} (hli : LinearIndepOn 𝕜 id (S : Set V)) :
    coneDim (hull 𝕜 (S : Set V)) = S.card := by
  rw [coneDim, span_hull, finrank_span_finset_eq_card hli]

/-- For subsets `P`, `Q` of a linearly independent set, `hull P ≤ hull Q` iff `P ⊆ Q`. -/
theorem hull_le_hull_iff {S P Q : Set V} (hli : LinearIndepOn 𝕜 id S) (hP : P ⊆ S)
    (hQ : Q ⊆ S) : hull 𝕜 P ≤ hull 𝕜 Q ↔ P ⊆ Q := by
  refine ⟨fun h p hp => ?_, Submodule.span_mono⟩
  by_contra hpQ
  have hspan : p ∈ Submodule.span 𝕜 Q := hull_le_span 𝕜 Q (h (subset_hull hp))
  have hins : LinearIndepOn 𝕜 id (insert p Q) := hli.mono (Set.insert_subset (hP hp) hQ)
  exact ((hli.mono hQ).notMem_span_iff (a := p)).2 ⟨hins, hpQ⟩ (by simpa using hspan)

/-- A face of the simplicial cone `hull S`, `S` a finite linearly independent set, is `hull T`
for a subset `T ⊆ S`. -/
theorem exists_finset_of_isFaceOf [FiniteDimensional 𝕜 V] {S : Finset V}
    (hli : LinearIndepOn 𝕜 id (S : Set V))
    {F : PointedCone 𝕜 V} (hF : F.IsFaceOf (hull 𝕜 (S : Set V))) :
    ∃ T ⊆ S, F = hull 𝕜 (T : Set V) := by
  classical
  obtain ⟨T, hTS, rfl⟩ := (isFaceOf_hull_iff S.finite_toSet hli).1 hF
  have hT : T.Finite := S.finite_toSet.subset hTS
  exact ⟨hT.toFinset, by simpa [← Finset.coe_subset] using hTS, by simp⟩

/-- A simplicial cone is spanned by a finite linearly independent `Finset`. -/
theorem exists_finset_of_isSimplicial {σ : PointedCone 𝕜 V} (hσ : σ.IsSimplicial) :
    ∃ S : Finset V, LinearIndepOn 𝕜 id (S : Set V) ∧ σ = hull 𝕜 (S : Set V) := by
  obtain ⟨s, hs, hli, rfl⟩ := hσ
  exact ⟨hs.toFinset, by simpa using hli, by simp⟩

/-- A proper face `σ` of a simplicial cone `hull S` lies in a face of `hull S` of dimension
`dim σ + 1`. -/
theorem exists_isFaceOf_coneDim_eq_succ [FiniteDimensional 𝕜 V] {S : Finset V}
    (hli : LinearIndepOn 𝕜 id (S : Set V))
    {σ : PointedCone 𝕜 V} (hσ : σ.IsFaceOf (hull 𝕜 (S : Set V))) (hne : σ ≠ hull 𝕜 (S : Set V)) :
    ∃ π : PointedCone 𝕜 V, π.IsFaceOf (hull 𝕜 (S : Set V)) ∧ σ < π ∧
      coneDim π = coneDim σ + 1 := by
  classical
  obtain ⟨T, hTS, rfl⟩ := exists_finset_of_isFaceOf hli hσ
  have hTS' : T ⊂ S := hTS.ssubset_of_ne (by rintro rfl; exact hne rfl)
  obtain ⟨s, hsS, hsT⟩ := Finset.exists_of_ssubset hTS'
  have hins : insert s T ⊆ S := Finset.insert_subset hsS hTS
  have hliT : LinearIndepOn 𝕜 id (T : Set V) := hli.mono (by exact_mod_cast hTS)
  have hliI : LinearIndepOn 𝕜 id ((insert s T : Finset V) : Set V) :=
    hli.mono (by exact_mod_cast hins)
  have hdim : coneDim (hull 𝕜 ((insert s T : Finset V) : Set V)) =
      coneDim (hull 𝕜 (T : Set V)) + 1 := by
    rw [coneDim_hull hliI, coneDim_hull hliT, Finset.card_insert_of_notMem hsT]
  refine ⟨_, (isFaceOf_hull_iff S.finite_toSet hli).2 ⟨_, by exact_mod_cast hins, rfl⟩,
    lt_of_le_of_ne (Submodule.span_mono (by simp [Set.subset_insert])) fun h => ?_, hdim⟩
  have := congrArg coneDim h
  omega

/-- The zero cone `hull ∅` has dimension `0`. -/
theorem coneDim_hull_empty : coneDim (hull 𝕜 (∅ : Set V)) = 0 := by
  simpa using coneDim_hull (𝕜 := 𝕜) (S := (∅ : Finset V)) (by simp)

/-! ### The order of `Γ̂` on the faces of `Γ` -/

variable {Γ : Finset (PointedCone 𝕜 V)}

/-- For faces `σ`, `τ` of `Γ`, `σ ≤ τ` in `Γ̂` iff `σ ≤ τ` as cones. -/
theorem TriangHat.of_le_of {σ τ : {σ // σ ∈ Γ}} : TriangHat.of σ ≤ TriangHat.of τ ↔ σ.1 ≤ τ.1 :=
  WithTop.coe_le_coe

/-- Every face of `Γ` lies strictly below the top element `1̂` of `Γ̂`. -/
theorem TriangHat.of_lt_top (σ : {σ // σ ∈ Γ}) : TriangHat.of σ < (⊤ : TriangHat Γ) :=
  WithTop.coe_lt_top σ

/-- The inclusion of the faces of `Γ` into `Γ̂` is injective. -/
theorem TriangHat.of_injective : Function.Injective (TriangHat.of : {σ // σ ∈ Γ} → TriangHat Γ) :=
  WithTop.coe_injective

/-- For faces `σ`, `τ` of `Γ`, `σ < τ` in `Γ̂` iff `σ < τ` as cones. -/
theorem TriangHat.of_lt_of {σ τ : {σ // σ ∈ Γ}} : TriangHat.of σ < TriangHat.of τ ↔ σ.1 < τ.1 :=
  WithTop.coe_lt_coe

/-- Every element of `Γ̂` is `1̂` or a face of `Γ`. -/
theorem eq_top_or_exists_of (x : TriangHat Γ) : x = ⊤ ∨ ∃ σ, x = TriangHat.of σ := by
  induction x using WithTop.recTopCoe with
  | top => exact Or.inl rfl
  | coe σ => exact Or.inr ⟨σ, rfl⟩

end TriangHatGrading

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open IncidenceAlgebra Pointwise

section General

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V]
  [Module 𝕜 V] [FiniteDimensional 𝕜 V] {C : PointedCone 𝕜 V} {Γ : Finset (PointedCone 𝕜 V)}

section TriangBasic

/-! Coordinates with respect to a basis, and with respect to a linearly independent set
through the basis `Module.Basis.extend` extending it. -/

omit [FiniteDimensional 𝕜 V] in
/-- The coordinates of a point of `hull (b '' U)` are nonnegative and vanish off `U`. -/
theorem repr_of_mem_hull {ι : Type*} (b : Module.Basis ι 𝕜 V) {U : Set ι} {x : V}
    (hx : x ∈ PointedCone.hull 𝕜 (b '' U)) :
    (∀ i, 0 ≤ b.repr x i) ∧ ∀ i ∉ U, b.repr x i = 0 := by
  classical
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨j, hj, rfl⟩ := h
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rw [b.repr_self, Finsupp.single_apply]; split_ifs <;> simp
    · rw [b.repr_self, Finsupp.single_apply, if_neg]; rintro rfl; exact hi hj
  | zero => simp
  | add x y _ _ hx hy =>
    exact ⟨fun i => by simpa using add_nonneg (hx.1 i) (hy.1 i),
      fun i hi => by simp [hx.2 i hi, hy.2 i hi]⟩
  | smul a x _ hx =>
    obtain ⟨a, ha⟩ := a
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · change 0 ≤ b.repr (a • x) i
      simpa using mul_nonneg ha (hx.1 i)
    · change b.repr (a • x) i = 0
      simp [hx.2 i hi]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FiniteDimensional 𝕜 V] in
/-- The coordinates of a point of `span (b '' U)` vanish off `U`. -/
theorem repr_of_mem_span {ι : Type*} (b : Module.Basis ι 𝕜 V) {U : Set ι} {x : V}
    (hx : x ∈ Submodule.span 𝕜 (b '' U)) : ∀ i ∉ U, b.repr x i = 0 := by
  classical
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨j, hj, rfl⟩ := h
    intro i hi
    rw [b.repr_self, Finsupp.single_apply, if_neg]; rintro rfl; exact hi hj
  | zero => simp
  | add x y _ _ hx hy => intro i hi; simp [hx i hi, hy i hi]
  | smul a x _ hx => intro i hi; simp [hx i hi]

omit [FiniteDimensional 𝕜 V] in
/-- For `U ⊆ U'`, a vector lies in `hull (b '' U') + span (b '' U)` iff its coordinates are
nonnegative on `U' ∖ U` and vanish off `U'`. -/
theorem mem_hull_add_span_iff {ι : Type*} (b : Module.Basis ι 𝕜 V) {U U' : Set ι}
    (hUU' : U ⊆ U') (v : V) :
    v ∈ (PointedCone.hull 𝕜 (b '' U') : Set V) + (Submodule.span 𝕜 (b '' U) : Set V) ↔
      (∀ i ∈ U' \ U, 0 ≤ b.repr v i) ∧ ∀ i ∉ U', b.repr v i = 0 := by
  classical
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    have hx' := repr_of_mem_hull b hx
    have hy' := repr_of_mem_span b hy
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simpa [hy' i hi.2] using hx'.1 i
    · simp [hx'.2 i hi, hy' i (fun h => hi (hUU' h))]
  · rintro ⟨h1, h2⟩
    have hv := b.linearCombination_repr v
    rw [Finsupp.linearCombination_apply, Finsupp.sum,
      ← Finset.sum_filter_add_sum_filter_not _ (fun i => i ∈ U)] at hv
    rw [add_comm] at hv
    refine ⟨_, ?_, _, ?_, hv⟩
    · refine Submodule.sum_mem _ fun i hi => ?_
      simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hi
      have hiU' : i ∈ U' := by_contra fun h => hi.1 (h2 i h)
      exact PointedCone.smul_mem _ (h1 i ⟨hiU', hi.2⟩)
        (Submodule.subset_span ⟨i, hiU', rfl⟩)
    · refine Submodule.sum_mem _ fun i hi => ?_
      simp only [Finset.mem_filter] at hi
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi.2, rfl⟩)

omit [FiniteDimensional 𝕜 V] in
/-- A vector lies in `hull (b '' U)` iff its coordinates are nonnegative on `U` and vanish
off `U`. -/
theorem mem_hull_iff {ι : Type*} (b : Module.Basis ι 𝕜 V) {U : Set ι} (v : V) :
    v ∈ PointedCone.hull 𝕜 (b '' U) ↔ (∀ i ∈ U, 0 ≤ b.repr v i) ∧ ∀ i ∉ U, b.repr v i = 0 := by
  simpa using mem_hull_add_span_iff b (Set.empty_subset U) v

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FiniteDimensional 𝕜 V] in
open Classical in
/-- The coordinate of a vector `s` of the extended basis. -/
theorem extend_repr_of_mem {S : Set V} (hli : LinearIndepOn 𝕜 id S) {s : V}
    (hs : s ∈ hli.extend (Set.subset_univ S)) (i : hli.extend (Set.subset_univ S)) :
    (Module.Basis.extend hli).repr s i = if (i : V) = s then 1 else 0 := by
  classical
  have h : s = Module.Basis.extend hli ⟨s, hs⟩ := by simp [Module.Basis.coe_extend]
  conv_lhs => rw [h]
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  simp [Subtype.ext_iff, eq_comm]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FiniteDimensional 𝕜 V] in
/-- A set of vectors of the extended basis is the image of its set of indices. -/
theorem image_extend {S U : Set V} (hli : LinearIndepOn 𝕜 id S)
    (hU : U ⊆ hli.extend (Set.subset_univ S)) :
    Module.Basis.extend hli '' {i | (i : V) ∈ U} = U := by
  rw [Module.Basis.coe_extend]
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_left, exists_prop,
    exists_eq_right_right]
  exact ⟨fun h => h.1, fun h => ⟨h, hU h⟩⟩

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FiniteDimensional 𝕜 V] in
open Classical in
/-- The coordinates of `∑_{s ∈ S} a_s s` in the basis extending `S`. -/
theorem extend_repr_sum {S : Set V} (hS : S.Finite) (hli : LinearIndepOn 𝕜 id S) (a : V → 𝕜)
    (i : hli.extend (Set.subset_univ S)) :
    (Module.Basis.extend hli).repr (∑ s ∈ hS.toFinset, a s • s) i =
      if (i : V) ∈ S then a i else 0 := by
  classical
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_congr rfl fun s hs => by
    rw [extend_repr_of_mem hli (hli.subset_extend _ (hS.mem_toFinset.1 hs))]]
  simp [mul_ite, Finset.sum_ite_eq]

omit [FiniteDimensional 𝕜 V] in
/-- Coordinates in a simplicial cone (the statement of `sum_smul_mem_hull_add_span_iff`). -/
theorem sum_mem_hull_add_span_iff {S U U' : Set V} (hS : S.Finite)
    (hli : LinearIndepOn 𝕜 id S) (hUU' : U ⊆ U') (hU'S : U' ⊆ S) (a : V → 𝕜) :
    ∑ s ∈ hS.toFinset, a s • s ∈
        (PointedCone.hull 𝕜 U' : Set V) + (Submodule.span 𝕜 U : Set V) ↔
      (∀ s ∈ U' \ U, 0 ≤ a s) ∧ ∀ s ∈ S \ U', a s = 0 := by
  classical
  have hT : S ⊆ hli.extend (Set.subset_univ S) := hli.subset_extend _
  have key := mem_hull_add_span_iff (Module.Basis.extend hli) (U := {i | (i : V) ∈ U})
    (U' := {i | (i : V) ∈ U'}) (fun i hi => hUU' hi) (∑ s ∈ hS.toFinset, a s • s)
  rw [image_extend hli (hUU'.trans (hU'S.trans hT)), image_extend hli (hU'S.trans hT)] at key
  rw [key]
  simp only [extend_repr_sum hS hli]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · simpa [hU'S hs.1] using h1 ⟨s, hT (hU'S hs.1)⟩ hs
    · simpa [hs.1] using h2 ⟨s, hT hs.1⟩ hs.2
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [if_pos (hU'S hi.1)]
      exact h1 _ hi
    · split_ifs with h
      exacts [h2 _ ⟨h, hi⟩, rfl]

omit [FiniteDimensional 𝕜 V] in
/-- `∑_{s ∈ S} a_s s` lies in `hull U'`, `U' ⊆ S`, iff `a ≥ 0` on `U'` and `a = 0` on
`S ∖ U'`. -/
theorem sum_mem_hull_iff {S U' : Set V} (hS : S.Finite) (hli : LinearIndepOn 𝕜 id S)
    (hU'S : U' ⊆ S) (a : V → 𝕜) :
    ∑ s ∈ hS.toFinset, a s • s ∈ PointedCone.hull 𝕜 U' ↔
      (∀ s ∈ U', 0 ≤ a s) ∧ ∀ s ∈ S \ U', a s = 0 := by
  simpa using sum_mem_hull_add_span_iff hS hli (Set.empty_subset U') hU'S a

end TriangBasic

/-- A simplicial cone is a convex polyhedral cone (p. 551). -/
@[enumerative_combinatorics "lem_4_5_p551_simplicial_polyhedral"]
theorem dualFG_of_isSimplicial {σ : PointedCone 𝕜 V} (hσ : σ.IsSimplicial) :
    σ.DualFG (LinearMap.id : Module.Dual 𝕜 V →ₗ[𝕜] Module.Dual 𝕜 V) := by
  classical
  obtain ⟨S, -, hli, rfl⟩ := hσ
  set b := Module.Basis.extend hli
  have : Finite (hli.extend (Set.subset_univ S)) := Module.Finite.finite_basis b
  set W : Set (Module.Dual 𝕜 V) :=
    Set.range b.coord ∪ (fun i => -b.coord i) '' {i | (i : V) ∉ S}
  have hW : W.Finite := (Set.finite_range _).union (Set.toFinite _)
  refine ⟨hW.toFinset, ?_⟩
  rw [hW.coe_toFinset]
  ext v
  have key := mem_hull_iff b (U := {i | (i : V) ∈ S}) v
  rw [image_extend hli (hli.subset_extend _)] at key
  rw [key, PointedCone.mem_dual]
  simp only [W, Set.mem_union, Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h1 : ∀ i, 0 ≤ b.repr v i := fun i => by simpa using h (Or.inl ⟨i, rfl⟩)
    refine ⟨fun i _ => h1 i, fun i hi => le_antisymm ?_ (h1 i)⟩
    simpa using h (Or.inr ⟨i, hi, rfl⟩)
  · rintro ⟨h1, h2⟩ w (⟨i, rfl⟩ | ⟨i, hi, rfl⟩)
    · by_cases hi : (i : V) ∈ S
      · simpa using h1 i hi
      · simp [h2 i hi]
    · simp [h2 i hi]

-- The signature (with `[FiniteDimensional 𝕜 V]`) is fixed by the statement contract.
set_option linter.unusedSectionVars false in
/-- Coordinates in a simplicial cone: for `S` finite and linearly independent and
`U ⊆ U' ⊆ S`, the vector `∑_{s ∈ S} a_s s` lies in `hull U' + span U` iff `a_s ≥ 0` for
`s ∈ U' ∖ U` and `a_s = 0` for `s ∈ S ∖ U'` (p. 551). -/
@[enumerative_combinatorics "lem_4_5_p551_hull_add_span"]
theorem sum_smul_mem_hull_add_span_iff {S U U' : Set V} (hS : S.Finite)
    (hli : LinearIndepOn 𝕜 id S) (hUU' : U ⊆ U') (hU'S : U' ⊆ S) (a : V → 𝕜) :
    ∑ s ∈ hS.toFinset, a s • s ∈
        (PointedCone.hull 𝕜 U' : Set V) + (Submodule.span 𝕜 U : Set V) ↔
      (∀ s ∈ U' \ U, 0 ≤ a s) ∧ ∀ s ∈ S \ U', a s = 0 :=
  sum_mem_hull_add_span_iff hS hli hUU' hU'S a

-- The signature (with `[FiniteDimensional 𝕜 V]`) is fixed by the statement contract.
set_option linter.unusedSectionVars false in
/-- In a triangulation, a member contained in another is a face of it (p. 551). -/
@[enumerative_combinatorics "lem_4_5_p551_le_isFaceOf"]
theorem IsTriangulation.isFaceOf_of_le (hΓ : IsTriangulation C Γ) {σ τ : PointedCone 𝕜 V}
    (hσ : σ ∈ Γ) (hτ : τ ∈ Γ) (hστ : σ ≤ τ) : σ.IsFaceOf τ := by
  have h := (hΓ.inter_face σ hσ τ hτ).2
  rwa [inf_eq_left.mpr hστ] at h

/-- A point `∑_{t ∈ T} a_t t` (`a_t ≥ 0`) of a member `hull T` of a triangulation lies in no
smaller member iff all `a_t > 0` (p. 551). -/
@[enumerative_combinatorics "lem_4_5_p551_relint"]
theorem IsTriangulation.forall_lt_not_mem_iff (hΓ : IsTriangulation C Γ) {T : Set V}
    (hT : T.Finite) (hli : LinearIndepOn 𝕜 id T) (hmem : PointedCone.hull 𝕜 T ∈ Γ) (a : V → 𝕜)
    (ha : ∀ t ∈ T, 0 ≤ a t) :
    (∀ ρ ∈ Γ, ρ < PointedCone.hull 𝕜 T → ∑ t ∈ hT.toFinset, a t • t ∉ ρ) ↔
      ∀ t ∈ T, 0 < a t := by
  classical
  constructor
  · intro h t ht
    refine lt_of_le_of_ne (ha t ht) fun hat => ?_
    have hsub : T \ {t} ⊆ T := Set.sdiff_subset
    have hface : (PointedCone.hull 𝕜 (T \ {t})).IsFaceOf (PointedCone.hull 𝕜 T) :=
      (isFaceOf_hull_iff hT hli).2 ⟨_, hsub, rfl⟩
    refine h _ (hΓ.face_mem _ hmem _ hface) (lt_of_le_of_ne hface.le fun heq => ?_) ?_
    · have hsum : ∑ s ∈ hT.toFinset, (if s = t then (1 : 𝕜) else 0) • s = t := by
        simp [ht]
      have ht' : ∑ s ∈ hT.toFinset, (if s = t then (1 : 𝕜) else 0) • s ∈
          PointedCone.hull 𝕜 (T \ {t}) := by
        rw [hsum, heq]; exact Submodule.subset_span ht
      rw [sum_mem_hull_iff hT hli hsub] at ht'
      simpa using ht'.2 t ⟨ht, by simp⟩
    · rw [sum_mem_hull_iff hT hli hsub]
      refine ⟨fun s hs => ha s hs.1, fun s hs => ?_⟩
      rw [show s = t by simpa [hs.1] using hs.2, ← hat]
  · intro h ρ hρ hlt hmemρ
    obtain ⟨T', hT', rfl⟩ := (isFaceOf_hull_iff hT hli).1 (hΓ.isFaceOf_of_le hρ hmem hlt.le)
    obtain ⟨t, htT, htT'⟩ : ∃ t ∈ T, t ∉ T' := by
      by_contra! hc
      exact hlt.ne (congrArg _ (hT'.antisymm hc))
    rw [sum_mem_hull_iff hT hli hT'] at hmemρ
    exact (h t htT).ne' (hmemρ.2 t ⟨htT, htT'⟩)

-- The signature (with `[FiniteDimensional 𝕜 V]`) is fixed by the statement contract.
set_option linter.unusedSectionVars false in
/-- If `y ∈ π ∈ Γ` lies in no smaller member of `Γ`, then every member of `Γ` containing `y`
contains `π` (p. 551). -/
@[enumerative_combinatorics "lem_4_5_p551_carrier_le"]
theorem IsTriangulation.le_of_mem_of_forall_lt_not_mem (hΓ : IsTriangulation C Γ)
    {π ρ : PointedCone 𝕜 V} (hπ : π ∈ Γ) {y : V} (hy : y ∈ π) (hmin : ∀ τ ∈ Γ, τ < π → y ∉ τ)
    (hρ : ρ ∈ Γ) (hyρ : y ∈ ρ) : π ≤ ρ := by
  have h : π ⊓ ρ ∈ Γ := hΓ.face_mem π hπ _ (hΓ.inter_face π hπ ρ hρ).1
  by_contra hne
  exact hmin _ h (lt_of_le_of_ne inf_le_left fun h' => hne (inf_eq_left.mp h'))
    (Submodule.mem_inf.2 ⟨hy, hyρ⟩)

/-- Triangulations are pure: a maximal member of a triangulation of `C` has dimension
`dim C` (p. 551). -/
@[enumerative_combinatorics "lem_4_5_p551_pure"]
theorem IsTriangulation.coneDim_eq_of_maximal (hΓ : IsTriangulation C Γ) {σ : PointedCone 𝕜 V}
    (hσ : σ ∈ Γ) (hmax : ∀ τ ∈ Γ, σ ≤ τ → τ = σ) : coneDim σ = coneDim C := by
  classical
  obtain ⟨S, hS, hli, hSσ⟩ := hΓ.simplicial σ hσ
  -- `y = ∑_{s ∈ S} s` lies in the relative interior of `σ`.
  set y : V := ∑ s ∈ hS.toFinset, (fun _ => (1 : 𝕜)) s • s with hy
  have hyσ : y ∈ σ := by
    rw [← hSσ, sum_mem_hull_iff hS hli subset_rfl]
    exact ⟨fun _ _ => zero_le_one, fun s hs => absurd hs.1 hs.2⟩
  have hmin : ∀ τ ∈ Γ, τ < σ → y ∉ τ := by
    have := (hΓ.forall_lt_not_mem_iff hS hli (hSσ ▸ hσ) (fun _ => 1)
      (fun _ _ => zero_le_one)).2 (fun _ _ => one_pos)
    rwa [hSσ] at this
  have hyρ : ∀ ρ ∈ Γ, ρ ≠ σ → y ∉ ρ := fun ρ hρ hne hy =>
    hne (hmax ρ hρ (hΓ.le_of_mem_of_forall_lt_not_mem hσ hyσ hmin hρ hy))
  -- Each other member `ρ` has a defining functional `w ρ` with `w ρ y < 0`.
  have hw : ∀ ρ, ∃ w : Module.Dual 𝕜 V, ρ ∈ Γ → ρ ≠ σ → (∀ x ∈ ρ, 0 ≤ w x) ∧ w y < 0 := by
    intro ρ
    by_cases h : ρ ∈ Γ ∧ ρ ≠ σ
    · obtain ⟨s, hs⟩ := dualFG_of_isSimplicial (hΓ.simplicial ρ h.1)
      have hy' : y ∉ PointedCone.dual LinearMap.id (s : Set (Module.Dual 𝕜 V)) :=
        hs ▸ hyρ ρ h.1 h.2
      simp only [PointedCone.mem_dual, not_forall, not_le] at hy'
      obtain ⟨w, hws, hwy⟩ := hy'
      refine ⟨w, fun _ _ => ⟨fun x hx => ?_, by simpa using hwy⟩⟩
      rw [← hs] at hx
      simpa using PointedCone.mem_dual.1 hx hws
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose w hw using hw
  have hσC : (σ : Set V) ⊆ C := fun x hx => by
    rw [← hΓ.cover]; exact Set.mem_iUnion₂.2 ⟨σ, hσ, hx⟩
  have hspan : Submodule.span 𝕜 (σ : Set V) = Submodule.span 𝕜 (C : Set V) := by
    refine le_antisymm (Submodule.span_mono hσC) (Submodule.span_le.2 fun z hz => ?_)
    have hnn : ∀ ρ ∈ Γ.erase σ, 0 ≤ |w ρ z| / -w ρ y := fun ρ hρ =>
      div_nonneg (abs_nonneg _)
        (neg_nonneg.2 (hw ρ (Finset.mem_of_mem_erase hρ) (Finset.ne_of_mem_erase hρ)).2.le)
    set M : 𝕜 := ∑ ρ ∈ Γ.erase σ, |w ρ z| / -w ρ y + 1 with hMdef
    have hM0 : 0 ≤ M := by linarith [Finset.sum_nonneg hnn]
    -- For `M` large, `M • y + z` lies in no member other than `σ`.
    have hM : ∀ ρ ∈ Γ, ρ ≠ σ → w ρ (M • y + z) < 0 := by
      intro ρ hρ hne
      have hpos : 0 < -w ρ y := neg_pos.2 (hw ρ hρ hne).2
      have h1 : |w ρ z| / -w ρ y < M := by
        linarith [Finset.single_le_sum hnn (Finset.mem_erase.2 ⟨hne, hρ⟩)]
      rw [div_lt_iff₀ hpos] at h1
      rw [map_add, map_smul, smul_eq_mul]
      linarith [le_abs_self (w ρ z)]
    have hp : M • y + z ∈ (C : Set V) := C.add_mem (C.smul_mem hM0 (hσC hyσ)) hz
    rw [← hΓ.cover] at hp
    obtain ⟨ρ, hρ, hpρ⟩ := Set.mem_iUnion₂.1 hp
    by_cases hρσ : ρ = σ
    · subst hρσ
      rw [show z = M • y + z - M • y by abel]
      exact Submodule.sub_mem _ (Submodule.subset_span hpρ)
        (Submodule.smul_mem _ _ (Submodule.subset_span hyσ))
    · exact absurd ((hw ρ hρ hρσ).1 _ hpρ) (not_le.2 (hM ρ hρ hρσ))
  unfold coneDim
  rw [hspan]

section TriangHatGrading

open PointedCone

omit [FiniteDimensional 𝕜 V] in
/-- A triangulation is nonempty: some member covers `0 ∈ C`. -/
theorem nonempty_of_isTriangulation (hΓ : IsTriangulation C Γ) : Γ.Nonempty := by
  have h0 : (0 : V) ∈ ⋃ σ ∈ Γ, (σ : Set V) := hΓ.cover ▸ C.zero_mem
  obtain ⟨σ, hσ, -⟩ := Set.mem_iUnion₂.1 h0
  exact ⟨σ, hσ⟩

omit [FiniteDimensional 𝕜 V] in
/-- The zero cone `hull ∅` lies below every cone. -/
theorem hull_empty_le (σ : PointedCone 𝕜 V) : hull 𝕜 (∅ : Set V) ≤ σ :=
  Submodule.span_le.2 (Set.empty_subset _)

/-- The zero cone `hull ∅` is a member of every triangulation. -/
theorem hull_empty_mem (hΓ : IsTriangulation C Γ) : hull 𝕜 (∅ : Set V) ∈ Γ := by
  obtain ⟨σ, hσ⟩ := nonempty_of_isTriangulation hΓ
  obtain ⟨S, hli, hS⟩ := exists_finset_of_isSimplicial (hΓ.simplicial σ hσ)
  exact hΓ.face_mem σ hσ _
    (hS ▸ (isFaceOf_hull_iff S.finite_toSet hli).2 ⟨∅, Set.empty_subset _, rfl⟩)

/-- Between members `σ < τ` of a triangulation there is a member `π`, `σ < π ≤ τ`, of
dimension `dim σ + 1`. -/
theorem exists_mem_lt_le_coneDim_eq (hΓ : IsTriangulation C Γ) {σ τ : PointedCone 𝕜 V}
    (hσ : σ ∈ Γ) (hτ : τ ∈ Γ) (hlt : σ < τ) :
    ∃ π ∈ Γ, σ < π ∧ π ≤ τ ∧ coneDim π = coneDim σ + 1 := by
  obtain ⟨S, hli, hS⟩ := exists_finset_of_isSimplicial (hΓ.simplicial τ hτ)
  have hface : σ.IsFaceOf (hull 𝕜 (S : Set V)) := hS ▸ hΓ.isFaceOf_of_le hσ hτ hlt.le
  obtain ⟨π, hπ, hσπ, hdim⟩ := exists_isFaceOf_coneDim_eq_succ hli hface (hS ▸ hlt.ne)
  exact ⟨π, hΓ.face_mem τ hτ π (hS ▸ hπ), hσπ, hS ▸ hπ.le, hdim⟩

end TriangHatGrading

/-- **Lemma 4.5.2**, first part. For a triangulation `Γ` of a pointed polyhedral cone `C`, the
poset `Γ̂` is graded of rank `d + 1`, where `d = dim C` (p. 551). -/
@[enumerative_combinatorics "lem_4_5_2a"]
theorem isGradedOfRank_triangHat
    (hC : C.DualFG (LinearMap.id : Module.Dual 𝕜 V →ₗ[𝕜] Module.Dual 𝕜 V))
    (hs : (C : ConvexCone 𝕜 V).Salient) (hΓ : IsTriangulation C Γ) :
    IsGradedOfRank (TriangHat Γ) (coneDim C + 1) := by
  -- the grading holds for every triangulation; `hC` and `hs` are the book's standing hypotheses
  have _ := hC
  have _ := hs
  have hbot := hull_empty_mem hΓ
  -- the rank function: `ρ(σ) = dim σ`, `ρ(1̂) = d + 1`
  let ρ : TriangHat Γ → ℕ := fun x => WithTop.recTopCoe (coneDim C + 1) (fun σ => coneDim σ.1) x
  refine (isGradedOfRank_of_rankFn ρ ?_ ?_ ?_).1
  · intro x hx
    rcases eq_top_or_exists_of x with rfl | ⟨σ, rfl⟩
    · exact absurd (hx le_top) (TriangHat.of_lt_top ⟨_, hbot⟩).not_ge
    · have h := hx (show TriangHat.of ⟨_, hbot⟩ ≤ TriangHat.of σ from
        TriangHat.of_le_of.2 (hull_empty_le σ.1))
      have hσ : σ.1 = PointedCone.hull 𝕜 ∅ := le_antisymm (TriangHat.of_le_of.1 h) (hull_empty_le _)
      change coneDim σ.1 = 0
      rw [hσ]
      exact coneDim_hull_empty
  · intro x y hxy
    rcases eq_top_or_exists_of x with rfl | ⟨σ, rfl⟩
    · exact absurd hxy.lt not_top_lt
    rcases eq_top_or_exists_of y with rfl | ⟨τ, rfl⟩
    · -- `σ ⋖ 1̂`: `σ` is a maximal member, of dimension `d` by purity
      change coneDim C + 1 = coneDim σ.1 + 1
      rw [hΓ.coneDim_eq_of_maximal σ.2 fun τ hτ hστ => ?_]
      by_contra hne
      exact hxy.2 ((TriangHat.of_lt_of (τ := ⟨τ, hτ⟩)).2 (lt_of_le_of_ne hστ (Ne.symm hne)))
        (TriangHat.of_lt_top _)
    · obtain ⟨π, hπ, hσπ, hπτ, hdim⟩ :=
        exists_mem_lt_le_coneDim_eq hΓ σ.2 τ.2 (TriangHat.of_lt_of.1 hxy.lt)
      have hπτ' : π = τ.1 := by
        by_contra h
        exact hxy.2 ((TriangHat.of_lt_of (τ := ⟨π, hπ⟩)).2 hσπ)
          ((TriangHat.of_lt_of (σ := ⟨π, hπ⟩)).2 (lt_of_le_of_ne hπτ h))
      change coneDim τ.1 = coneDim σ.1 + 1
      rw [← hπτ', hdim]
  · intro x hx
    rcases eq_top_or_exists_of x with rfl | ⟨σ, rfl⟩
    · rfl
    · exact absurd (hx le_top) (TriangHat.of_lt_top σ).not_ge

/-- **Lemma 4.5.2**, `μ(σ, τ) = (-1)^{dim τ - dim σ}` for `σ ≤ τ < 1̂` in `Γ̂` (p. 551). -/
@[enumerative_combinatorics "lem_4_5_2b"]
theorem mu_triangHat_of_le
    (hC : C.DualFG (LinearMap.id : Module.Dual 𝕜 V →ₗ[𝕜] Module.Dual 𝕜 V))
    (hs : (C : ConvexCone 𝕜 V).Salient) (hΓ : IsTriangulation C Γ) {σ τ : {σ // σ ∈ Γ}}
    (hστ : σ.1 ≤ τ.1) :
    mu ℤ (TriangHat.of σ) (TriangHat.of τ) = (-1) ^ (coneDim τ.1 - coneDim σ.1) := by
  -- this holds for every triangulation; `hC` and `hs` are the book's standing hypotheses
  have _ := hC
  have _ := hs
  classical
  -- `τ = hull S` and `σ = hull T` with `T ⊆ S`; the interval `[σ, τ]` is `[T, S]` in `Finset V`
  obtain ⟨S, hli, hS⟩ := exists_finset_of_isSimplicial (hΓ.simplicial τ.1 τ.2)
  have hface : ∀ {π}, π ∈ Γ → π ≤ τ.1 → π.IsFaceOf (PointedCone.hull 𝕜 (S : Set V)) :=
    fun hπ hπτ => hS ▸ hΓ.isFaceOf_of_le hπ τ.2 hπτ
  obtain ⟨T, hTS, hT⟩ := exists_finset_of_isFaceOf hli (hface σ.2 hστ)
  have hsub : ∀ {P : Finset V}, P ⊆ S → PointedCone.hull 𝕜 (P : Set V) ∈ Γ := fun hP =>
    hΓ.face_mem τ.1 τ.2 _
      (hS ▸ (isFaceOf_hull_iff S.finite_toSet hli).2 ⟨_, by exact_mod_cast hP, rfl⟩)
  have hle : ∀ {P Q : Finset V}, P ⊆ S → Q ⊆ S →
      (PointedCone.hull 𝕜 (P : Set V) ≤ PointedCone.hull 𝕜 (Q : Set V) ↔ P ⊆ Q) :=
    fun hP hQ =>
      (hull_le_hull_iff hli (by exact_mod_cast hP) (by exact_mod_cast hQ)).trans Finset.coe_subset
  let f : Set.Icc T S → Set.Icc (TriangHat.of σ) (TriangHat.of τ) := fun P =>
    ⟨TriangHat.of ⟨PointedCone.hull 𝕜 (P.1 : Set V), hsub P.2.2⟩,
      TriangHat.of_le_of.2 (by rw [hT]; exact (hle hTS P.2.2).2 P.2.1),
      TriangHat.of_le_of.2 (by rw [hS]; exact (hle P.2.2 subset_rfl).2 P.2.2)⟩
  have hf : ∀ P Q, f P ≤ f Q ↔ P ≤ Q := fun P Q =>
    (Subtype.mk_le_mk.trans TriangHat.of_le_of).trans
      ((hle P.2.2 Q.2.2).trans Subtype.mk_le_mk.symm)
  have hsurj : Function.Surjective (OrderEmbedding.ofMapLEIff f hf) := by
    rintro ⟨x, hx1, hx2⟩
    rcases eq_top_or_exists_of x with rfl | ⟨π, rfl⟩
    · exact absurd hx2 (TriangHat.of_lt_top τ).not_ge
    obtain ⟨P, hPS, hP⟩ := exists_finset_of_isFaceOf hli (hface π.2 (TriangHat.of_le_of.1 hx2))
    have hTP : T ⊆ P := (hle hTS hPS).1 (hT ▸ hP ▸ TriangHat.of_le_of.1 hx1)
    exact ⟨⟨P, hTP, hPS⟩, Subtype.ext (congrArg TriangHat.of (Subtype.ext hP.symm))⟩
  rw [mu_eq_of_orderIso (RelIso.ofSurjective _ hsurj).symm, mu_finset, if_pos hTS,
    Finset.card_sdiff_of_subset hTS, hS, hT, coneDim_hull hli,
    coneDim_hull (hli.mono (by exact_mod_cast hTS))]

section Euler

/-! ### Helpers for the Euler relations of a triangulation -/

/-- Finitely many conditions, each holding for all small `ε > 0`, hold together for all small
`ε > 0`. -/
theorem exists_pos_forall_finset {ι : Type*} (s : Finset ι) (P : ι → 𝕜 → Prop)
    (h : ∀ i ∈ s, ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ → P i ε) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ → ∀ i ∈ s, P i ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert i s _ ih =>
    obtain ⟨δ₁, hδ₁, H₁⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨δ₂, hδ₂, H₂⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε hεδ j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact H₁ ε hε (hεδ.trans (min_le_left _ _))
    · exact H₂ ε hε (hεδ.trans (min_le_right _ _)) j hj

/-- If `0 < a`, then `0 < a + ε * b` for all sufficiently small `ε > 0`. -/
theorem exists_pos_forall_add_mul_pos {a : 𝕜} (b : 𝕜) (ha : 0 < a) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ → 0 < a + ε * b := by
  have hb : 0 < |b| + 1 := by positivity
  refine ⟨a / (|b| + 1), div_pos ha hb, fun ε hε hεδ => ?_⟩
  have h₁ : ε * (|b| + 1) ≤ a := (le_div_iff₀ hb).1 hεδ
  have h₂ : -(ε * |b|) ≤ ε * b := by nlinarith [neg_abs_le b]
  nlinarith

/-- An alternating sum over an interval of the boolean lattice. -/
theorem sum_powerset_filter_neg_one_pow {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : A ⊆ B) :
    ∑ P ∈ B.powerset with A ⊆ P, (-1 : ℤ) ^ P.card = if A = B then (-1) ^ B.card else 0 := by
  have key : ∑ P ∈ B.powerset with A ⊆ P, (-1 : ℤ) ^ P.card =
      ∑ Q ∈ (B \ A).powerset, (-1 : ℤ) ^ A.card * (-1) ^ Q.card := by
    refine Finset.sum_bij' (fun P _ => P \ A) (fun Q _ => A ∪ Q) ?_ ?_ ?_ ?_ ?_
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_powerset] at hP ⊢
      exact Finset.sdiff_subset_sdiff hP.1 le_rfl
    · intro Q hQ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hQ ⊢
      exact ⟨Finset.union_subset h (hQ.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_powerset] at hP
      exact Finset.union_sdiff_of_subset hP.2
    · intro Q hQ
      simp only [Finset.mem_powerset] at hQ
      exact Finset.union_sdiff_cancel_left
        (Finset.disjoint_of_subset_right hQ Finset.disjoint_sdiff)
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_powerset] at hP
      rw [← pow_add, add_comm, Finset.card_sdiff_add_card_eq_card hP.2]
  rw [key, ← Finset.mul_sum, Finset.sum_powerset_neg_one_pow_card]
  simp only [Finset.sdiff_eq_empty_iff_subset]
  by_cases hAB : A = B
  · subst hAB; simp
  · have : ¬ B ⊆ A := fun hBA => hAB (Finset.Subset.antisymm h hBA)
    simp [hAB, this]

omit [FiniteDimensional 𝕜 V] in
/-- The sum of the generators is a relative interior point of `hull P`: moving from it in a
direction of `span P` stays in `hull P` for a short time. -/
theorem exists_pos_forall_sum_add_smul_mem_hull {P : Set V} (hP : P.Finite) {v : V}
    (hv : v ∈ Submodule.span 𝕜 P) :
    ∃ δ > (0 : 𝕜), ∀ ε : 𝕜, 0 < ε → ε ≤ δ →
      ∑ p ∈ hP.toFinset, p + ε • v ∈ PointedCone.hull 𝕜 P := by
  rw [← hP.coe_toFinset] at hv
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hv
  obtain ⟨δ, hδ, H⟩ := exists_pos_forall_finset hP.toFinset (fun p ε => 0 < 1 + ε * f p)
    fun p _ => exists_pos_forall_add_mul_pos (f p) one_pos
  refine ⟨δ, hδ, fun ε hε hεδ => ?_⟩
  have heq : ∑ p ∈ hP.toFinset, p + ε • v = ∑ p ∈ hP.toFinset, (1 + ε * f p) • p := by
    rw [← hf, Finset.smul_sum]
    simp only [add_smul, one_smul, mul_smul, Finset.sum_add_distrib]
  rw [heq]
  exact Submodule.sum_mem _ fun p hp =>
    Submodule.smul_mem _ (⟨1 + ε * f p, (H ε hε hεδ p hp).le⟩ : {c : 𝕜 // 0 ≤ c})
      (Submodule.subset_span (hP.mem_toFinset.1 hp))

omit [FiniteDimensional 𝕜 V] in
/-- A point outside a polyhedral cone stays outside after a short move. -/
theorem exists_pos_forall_add_smul_not_mem {ρ : PointedCone 𝕜 V}
    (hρ : ρ.DualFG (LinearMap.id : Module.Dual 𝕜 V →ₗ[𝕜] Module.Dual 𝕜 V)) {y : V} (hy : y ∉ ρ)
    (v : V) : ∃ δ > (0 : 𝕜), ∀ ε : 𝕜, 0 < ε → ε ≤ δ → y + ε • v ∉ ρ := by
  obtain ⟨s, rfl⟩ := hρ
  rw [PointedCone.mem_dual] at hy
  push Not at hy
  obtain ⟨w, hws, hw⟩ := hy
  rw [LinearMap.id_apply] at hw
  obtain ⟨δ, hδ, H⟩ := exists_pos_forall_add_mul_pos (-(w v)) (neg_pos.2 hw)
  refine ⟨δ, hδ, fun ε hε hεδ hmem => ?_⟩
  have h₁ := PointedCone.mem_dual.1 hmem hws
  have h₂ := H ε hε hεδ
  simp only [LinearMap.id_apply, map_add, map_smul, smul_eq_mul] at h₁
  linarith

/-- The points of `D` on which a functional nonnegative on `D` vanishes form a face of `D`. -/
theorem exists_isFaceOf_ker {D : PointedCone 𝕜 V} {w : Module.Dual 𝕜 V}
    (hw : ∀ x ∈ D, 0 ≤ w x) :
    ∃ F : PointedCone 𝕜 V, F.IsFaceOf D ∧ ∀ x, x ∈ F ↔ x ∈ D ∧ w x = 0 := by
  refine ⟨D ⊓ PointedCone.ofSubmodule (LinearMap.ker w), ?_, fun x => ?_⟩
  · refine isFaceOf_of_coe_eq_setOf (J := {w}) (by simpa using hw) ?_
    ext x
    simp
  · simp

/-- A proper face of a cone has strictly smaller dimension. -/
theorem coneDim_lt_of_isFaceOf_ne {D F : PointedCone 𝕜 V} (hF : F.IsFaceOf D) (hne : F ≠ D) :
    coneDim F < coneDim D := by
  have hle : coneDim F ≤ coneDim D :=
    Submodule.finrank_mono (Submodule.span_mono (SetLike.coe_subset_coe.mpr hF.le))
  exact lt_of_le_of_ne hle fun h => hne (eq_of_isFaceOf_of_coneDim_eq hF h)

omit [FiniteDimensional 𝕜 V] in
/-- Every member of a triangulation of `C` is contained in `C`. -/
theorem le_of_mem_triang (hΓ : IsTriangulation C Γ) {τ : PointedCone 𝕜 V} (hτ : τ ∈ Γ) :
    τ ≤ C := fun x hx => by
  have : x ∈ ⋃ σ ∈ Γ, (σ : Set V) := Set.mem_biUnion hτ hx
  rwa [hΓ.cover] at this

/-- Every member of a triangulation of `C` has dimension at most `coneDim C`. -/
theorem coneDim_le_of_mem_triang (hΓ : IsTriangulation C Γ) {τ : PointedCone 𝕜 V}
    (hτ : τ ∈ Γ) : coneDim τ ≤ coneDim C :=
  Submodule.finrank_mono
    (Submodule.span_mono (SetLike.coe_subset_coe.mpr (le_of_mem_triang hΓ hτ)))

/-- A member of a triangulation of `C` of full dimension spans the same subspace as `C`. -/
theorem span_eq_of_coneDim_eq (hΓ : IsTriangulation C Γ) {τ : PointedCone 𝕜 V} (hτ : τ ∈ Γ)
    (hd : coneDim τ = coneDim C) :
    Submodule.span 𝕜 (τ : Set V) = Submodule.span 𝕜 (C : Set V) :=
  Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_mono (SetLike.coe_subset_coe.mpr (le_of_mem_triang hΓ hτ))) hd

/-- Every member of a triangulation lies in a member of full dimension. -/
theorem exists_le_coneDim_eq (hΓ : IsTriangulation C Γ) {ρ : PointedCone 𝕜 V} (hρ : ρ ∈ Γ) :
    ∃ τ ∈ Γ, ρ ≤ τ ∧ coneDim τ = coneDim C := by
  obtain ⟨τ, hρτ, hmax⟩ := Finset.exists_le_maximal Γ hρ
  refine ⟨τ, hmax.1, hρτ, hΓ.coneDim_eq_of_maximal hmax.1 fun τ' hτ' h => ?_⟩
  exact le_antisymm (hmax.2 hτ' h) h

omit [FiniteDimensional 𝕜 V] in
/-- Moving from the sum of the generators of `hull P` in a direction of `D + span P`, for a cone
`D ⊇ hull P`, stays in `D` for a short time. -/
theorem tiling_exists_pos_forall_mem {P : Set V} (hP : P.Finite) {D : PointedCone 𝕜 V}
    (hPD : PointedCone.hull 𝕜 P ≤ D) {q : V}
    (hq : q ∈ (D : Set V) +
      (Submodule.span 𝕜 (PointedCone.hull 𝕜 P : Set V) : Set V)) :
    ∃ δ : 𝕜, 0 < δ ∧ ∀ ε : 𝕜, 0 < ε → ε ≤ δ → ∑ p ∈ hP.toFinset, p + ε • q ∈ D := by
  obtain ⟨t, ht, p, hp, rfl⟩ := Set.mem_add.mp hq
  rw [SetLike.mem_coe, span_hull] at hp
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_sum_add_smul_mem_hull hP hp
  refine ⟨δ, hδ, fun ε hε hεδ => ?_⟩
  convert D.add_mem (hPD (h ε hε hεδ)) (D.smul_mem hε.le ht) using 1
  rw [smul_add]
  abel

omit [FiniteDimensional 𝕜 V] in
/-- A cone contained in none of finitely many subspaces has a point outside all of them. -/
theorem generic_exists_mem_forall_not_mem (τ : PointedCone 𝕜 V) (s : Finset (Submodule 𝕜 V))
    (h : ∀ W ∈ s, ∃ a ∈ τ, a ∉ W) : ∃ q ∈ τ, ∀ W ∈ s, q ∉ W := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, τ.zero_mem, by simp⟩
  | insert W s hWs ih =>
    obtain ⟨q, hqτ, hq⟩ := ih fun W' hW' => h W' (Finset.mem_insert_of_mem hW')
    by_cases hqW : q ∈ W
    swap
    · exact ⟨q, hqτ, by simpa [hqW] using hq⟩
    obtain ⟨a, haτ, haW⟩ := h W (Finset.mem_insert_self _ _)
    have hmem : ∀ k : ℕ, q + ((k : 𝕜) + 1) • a ∈ τ := fun k =>
      τ.add_mem hqτ (τ.smul_mem (by positivity : (0 : 𝕜) ≤ (k : 𝕜) + 1) haτ)
    have hnW : ∀ k : ℕ, q + ((k : 𝕜) + 1) • a ∉ W := by
      intro k hk
      have : ((k : 𝕜) + 1) • a ∈ W := by simpa using W.sub_mem hk hqW
      exact haW ((W.smul_mem_iff (by positivity)).1 this)
    by_contra hcon
    push Not at hcon
    have hall : ∀ k : ℕ, ∃ W' ∈ s, q + ((k : 𝕜) + 1) • a ∈ W' := by
      intro k
      obtain ⟨W', hW', hx⟩ := hcon _ (hmem k)
      rcases Finset.mem_insert.1 hW' with rfl | hW'
      · exact absurd hx (hnW k)
      · exact ⟨W', hW', hx⟩
    choose f hf hfx using hall
    obtain ⟨k, -, l, -, hkl, hfkl⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (s.card + 1)) (t := s) (f := f) (by simp) (fun k _ => hf k)
    have hsub := (f k).sub_mem (hfx k) (hfkl ▸ hfx l)
    have hsub' : ((k : 𝕜) - l) • a ∈ f k := by
      convert hsub using 1
      simp only [sub_smul, add_smul]
      abel
    have hkl' : (k : 𝕜) - l ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hkl)
    have ha : a ∈ f k := ((f k).smul_mem_iff hkl').1 hsub'
    exact hq _ (hf k) (by simpa using (f k).sub_mem (hfx k) ((f k).smul_mem ((k : 𝕜) + 1) ha))

omit [FiniteDimensional 𝕜 V] in
open Classical in
/-- A sum over the interval `[σ, 1̂)` of `Γ̂` is a sum over the members of `Γ` containing `σ`. -/
theorem mu_sum_Ico_top {M : Type*} [AddCommMonoid M] (σ : {σ // σ ∈ Γ})
    (f : TriangHat Γ → M) :
    ∑ x ∈ Finset.Ico (TriangHat.of σ) ⊤, f x =
      ∑ π ∈ Γ with σ.1 ≤ π, if h : π ∈ Γ then f (TriangHat.of ⟨π, h⟩) else 0 := by
  symm
  refine Finset.sum_bij' (fun π hπ => TriangHat.of ⟨π, (Finset.mem_filter.1 hπ).1⟩)
    (fun x _ => WithTop.untopD σ x |>.1) ?_ ?_ ?_ ?_ ?_
  · intro π hπ
    rw [Finset.mem_Ico]
    exact ⟨WithTop.coe_le_coe.2 (Finset.mem_filter.1 hπ).2, WithTop.coe_lt_top _⟩
  · intro x hx
    rw [Finset.mem_Ico] at hx
    induction x using WithTop.recTopCoe with
    | top => exact absurd hx.2 (lt_irrefl _)
    | coe π =>
      have h : ((σ : WithTop {σ // σ ∈ Γ}) ≤ π) := hx.1
      have h' : σ ≤ π := WithTop.coe_le_coe.1 h
      exact Finset.mem_filter.2 ⟨π.2, h'⟩
  · exact fun _ _ => rfl
  · intro x hx
    rw [Finset.mem_Ico] at hx
    induction x using WithTop.recTopCoe with
    | top => exact absurd hx.2 (lt_irrefl _)
    | coe π => rfl
  · intro π hπ
    rw [dif_pos (Finset.mem_filter.1 hπ).1]

open Classical in
/-- The Möbius function from a cone `σ` of the triangulation `Γ` to the adjoined top element
equals `-((-1) ^ coneDim σ * s)`, where `s` is the sum of `(-1) ^ coneDim π` over the members
`π ∈ Γ` with `σ ≤ π`. -/
theorem mu_top_eq_neg_sum
    (hC : C.DualFG (LinearMap.id : Module.Dual 𝕜 V →ₗ[𝕜] Module.Dual 𝕜 V))
    (hs : (C : ConvexCone 𝕜 V).Salient) (hΓ : IsTriangulation C Γ) (σ : {σ // σ ∈ Γ}) :
    mu ℤ (TriangHat.of σ) ⊤ =
      -((-1) ^ coneDim σ.1 * ∑ π ∈ Γ with σ.1 ≤ π, (-1 : ℤ) ^ coneDim π) := by
  rw [mu_apply, if_neg (show TriangHat.of σ ≠ ⊤ from WithTop.coe_ne_top), mu_sum_Ico_top,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun π hπ => ?_
  obtain ⟨hπΓ, hσπ⟩ := Finset.mem_filter.1 hπ
  rw [dif_pos hπΓ, mu_triangHat_of_le hC hs hΓ (τ := ⟨π, hπΓ⟩) hσπ]
  have hle : coneDim σ.1 ≤ coneDim π :=
    Submodule.finrank_mono (Submodule.span_mono (show (σ.1 : Set V) ⊆ π from hσπ))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, Nat.add_sub_cancel_left, pow_add (-1 : ℤ) (coneDim σ.1) k, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul]
  norm_num

/-- The alternating sum over the subsets of `F` containing both `T` and `N`. -/
theorem sum_powerset_filter_subset_and_subset_neg_one_pow {α : Type*} [DecidableEq α]
    {F T N : Finset α}
    (hT : T ⊆ F) (hN : N ⊆ F) :
    ∑ P ∈ F.powerset with T ⊆ P ∧ N ⊆ P, (-1 : ℤ) ^ P.card =
      if T ∪ N = F then (-1) ^ F.card else 0 := by
  rw [← sum_powerset_filter_neg_one_pow (Finset.union_subset hT hN)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext P
  simp [Finset.union_subset_iff]

/-- A member of a triangulation contained in a member `hull F` (`F` linearly independent) is
`hull P` for some `P ⊆ F`. -/
theorem exists_subset_eq_hull_of_le_hull (hΓ : IsTriangulation C Γ) {F : Finset V}
    (hli : LinearIndepOn 𝕜 id (F : Set V)) (hτ : PointedCone.hull 𝕜 (F : Set V) ∈ Γ)
    {π : PointedCone 𝕜 V} (hπ : π ∈ Γ) (hle : π ≤ PointedCone.hull 𝕜 (F : Set V)) :
    ∃ P ⊆ F, π = PointedCone.hull 𝕜 (P : Set V) :=
  exists_finset_of_isFaceOf hli (hΓ.isFaceOf_of_le hπ hτ hle)

open Classical in
/-- The members of `Γ` below `hull F` are the cones `hull P`, `P ⊆ F`, each once. -/
theorem sum_filter_le_hull_neg_one_pow_eq_sum_powerset (hΓ : IsTriangulation C Γ) {F : Finset V}
    (hli : LinearIndepOn 𝕜 id (F : Set V)) {τ : PointedCone 𝕜 V}
    (hτF : τ = PointedCone.hull 𝕜 (F : Set V)) (hτ : τ ∈ Γ)
    (p : PointedCone 𝕜 V → Prop) :
    ∑ π ∈ Γ with π ≤ τ ∧ p π, (-1 : ℤ) ^ coneDim π =
      ∑ P ∈ F.powerset with p (PointedCone.hull 𝕜 ((P : Finset V) : Set V)),
        (-1 : ℤ) ^ P.card := by
  subst hτF
  have hset : (Γ.filter fun π => π ≤ PointedCone.hull 𝕜 (F : Set V) ∧ p π) =
      (F.powerset.filter fun (P : Finset V) => p (PointedCone.hull 𝕜 (P : Set V))).image
        fun (P : Finset V) => PointedCone.hull 𝕜 (P : Set V) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨hπ, hle, hp⟩
      obtain ⟨P, hPF, rfl⟩ := exists_subset_eq_hull_of_le_hull hΓ hli hτ hπ hle
      exact ⟨P, ⟨hPF, hp⟩, rfl⟩
    · rintro ⟨P, ⟨hPF, hp⟩, rfl⟩
      refine ⟨hΓ.face_mem _ hτ _ ((isFaceOf_hull_iff F.finite_toSet hli).2
        ⟨P, Finset.coe_subset.2 hPF, rfl⟩), ?_, hp⟩
      exact (hull_le_hull_iff hli (Finset.coe_subset.2 hPF) subset_rfl).2
        (Finset.coe_subset.2 hPF)
  rw [hset, Finset.sum_image]
  · refine Finset.sum_congr rfl fun P hP => ?_
    have hPF : P ⊆ F := Finset.mem_powerset.1 (Finset.mem_filter.1 hP).1
    rw [coneDim_hull (hli.mono (Finset.coe_subset.2 hPF))]
  · intro P₁ hP₁ P₂ hP₂ h
    have h₁ : P₁ ⊆ F := Finset.mem_powerset.1 (Finset.mem_filter.1 hP₁).1
    have h₂ : P₂ ⊆ F := Finset.mem_powerset.1 (Finset.mem_filter.1 hP₂).1
    have a := (hull_le_hull_iff hli (Finset.coe_subset.2 h₁)
      (Finset.coe_subset.2 h₂)).1 h.le
    have b := (hull_le_hull_iff hli (Finset.coe_subset.2 h₂)
      (Finset.coe_subset.2 h₁)).1 h.ge
    exact Finset.Subset.antisymm (Finset.coe_subset.1 a) (Finset.coe_subset.1 b)

/-- `sum_smul_mem_hull_add_span_iff` for a finset of generators. -/
theorem sum_smul_mem_hull_add_span_iff_of_finset {F : Finset V}
    (hli : LinearIndepOn 𝕜 id (F : Set V)) {U U' : Set V}
    (hUU' : U ⊆ U') (hU'F : U' ⊆ F) (a : V → 𝕜) :
    ∑ s ∈ F, a s • s ∈
        (PointedCone.hull 𝕜 U' : Set V) + (Submodule.span 𝕜 U : Set V) ↔
      (∀ s ∈ U' \ U, 0 ≤ a s) ∧ ∀ s ∈ (F : Set V) \ U', a s = 0 := by
  have := sum_smul_mem_hull_add_span_iff F.finite_toSet hli hUU' hU'F a
  rwa [Finset.finite_toSet_toFinset] at this

omit [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V] in
/-- The sign conditions of `sum_smul_mem_hull_add_span_iff_of_finset` for `U' = F` say that the
negative coordinates of `c` lie in `P`. -/
theorem filter_neg_subset_iff {F P : Finset V} (c : V → 𝕜) :
    ((∀ s ∈ (F : Set V) \ (P : Set V), 0 ≤ c s) ∧ ∀ s ∈ (F : Set V) \ (F : Set V), c s = 0) ↔
      F.filter (fun s => c s < 0) ⊆ P := by
  constructor
  · rintro ⟨h, -⟩ s hs
    rw [Finset.mem_filter] at hs
    by_contra hsP
    exact absurd (h s ⟨Finset.mem_coe.2 hs.1, hsP⟩) (not_le.2 hs.2)
  · intro h
    refine ⟨fun s hs => ?_, fun s hs => absurd hs.1 hs.2⟩
    by_contra hneg
    exact hs.2 (Finset.mem_coe.2 (h (Finset.mem_filter.2 ⟨hs.1, not_le.1 hneg⟩)))

omit [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V] in
open Classical in
/-- For `c` nonvanishing on `F`, the sign conditions of `sum_smul_mem_hull_add_span_iff_of_finset`
for `-c` and `T ⊆ F` say that `T` and the negative coordinates of `c` cover `F`. -/
theorem union_filter_neg_eq_iff {F T : Finset V} (hTF : T ⊆ F) {c : V → 𝕜}
    (hc0 : ∀ s ∈ F, c s ≠ 0) :
    ((∀ s ∈ (F : Set V) \ (T : Set V), 0 ≤ -c s) ∧ ∀ s ∈ (F : Set V) \ (F : Set V), -c s = 0) ↔
      T ∪ F.filter (fun s => c s < 0) = F := by
  constructor
  · rintro ⟨h, -⟩
    refine Finset.Subset.antisymm (Finset.union_subset hTF (Finset.filter_subset _ _))
      fun s hs => ?_
    rw [Finset.mem_union]
    by_cases hsT : s ∈ T
    · exact Or.inl hsT
    · refine Or.inr (Finset.mem_filter.2 ⟨hs, ?_⟩)
      have := h s ⟨Finset.mem_coe.2 hs, hsT⟩
      exact lt_of_le_of_ne (by linarith) (hc0 s hs)
  · intro h
    refine ⟨fun s hs => ?_, fun s hs => absurd hs.1 hs.2⟩
    have hs' : s ∈ T ∪ F.filter (fun s => c s < 0) := by
      rw [h]
      exact Finset.mem_coe.1 hs.1
    rcases Finset.mem_union.1 hs' with hsT | hsN
    · exact absurd hsT hs.2
    · linarith [(Finset.mem_filter.1 hsN).2]

open Classical in
/-- A vector outside the span of every lower-dimensional member of `Γ` has all coordinates
nonzero in a full-dimensional simplicial member `hull F`. -/
theorem coeff_ne_zero_of_forall_not_mem_span (hΓ : IsTriangulation C Γ) {q : V}
    (hq : ∀ ρ ∈ Γ, coneDim ρ < coneDim C → q ∉ Submodule.span 𝕜 (ρ : Set V))
    {F : Finset V} (hli : LinearIndepOn 𝕜 id (F : Set V))
    (hτ : PointedCone.hull 𝕜 (F : Set V) ∈ Γ) (hdF : coneDim C = F.card) {c : V → 𝕜}
    (hcq : ∑ s ∈ F, c s • s = q) : ∀ s ∈ F, c s ≠ 0 := by
  intro s hs h0
  have hρ : PointedCone.hull 𝕜 ((F.erase s : Finset V) : Set V) ∈ Γ :=
    hΓ.face_mem _ hτ _ ((isFaceOf_hull_iff F.finite_toSet hli).2
      ⟨_, Finset.coe_subset.2 (Finset.erase_subset s F), rfl⟩)
  have hdim : coneDim (PointedCone.hull 𝕜 ((F.erase s : Finset V) : Set V)) < coneDim C := by
    rw [coneDim_hull (hli.mono (Finset.coe_subset.2 (Finset.erase_subset s F))),
      hdF,
      Finset.card_erase_of_mem hs]
    have : 0 < F.card := Finset.card_pos.2 ⟨s, hs⟩
    omega
  refine hq _ hρ hdim ?_
  rw [span_hull, ← hcq, ← Finset.sum_erase F (a := s) (by rw [h0, zero_smul])]
  exact Submodule.sum_mem _ fun x hx =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 hx))

open Classical in
/-- `sum_filter_le_neg_one_pow` for `τ = hull F`, `F` a linearly independent finset. -/
theorem sum_filter_le_neg_one_pow_of_eq_hull (hΓ : IsTriangulation C Γ) {q : V}
    (hqC : q ∈ Submodule.span 𝕜 (C : Set V))
    (hq : ∀ ρ ∈ Γ, coneDim ρ < coneDim C → q ∉ Submodule.span 𝕜 (ρ : Set V))
    {σ : PointedCone 𝕜 V} {F : Finset V} (hli : LinearIndepOn 𝕜 id (F : Set V)) (hσ : σ ∈ Γ)
    {τ : PointedCone 𝕜 V} (hτF : τ = PointedCone.hull 𝕜 (F : Set V)) (hτ : τ ∈ Γ)
    (hd : coneDim τ = coneDim C) (hστ : σ ≤ τ) :
    ∑ π ∈ Γ with σ ≤ π ∧ π ≤ τ ∧ q ∈ (τ : Set V) + (Submodule.span 𝕜 (π : Set V) : Set V),
        (-1 : ℤ) ^ coneDim π =
      (-1) ^ coneDim C *
        if -q ∈ (τ : Set V) + (Submodule.span 𝕜 (σ : Set V) : Set V) then 1 else 0 := by
  have hτ' : PointedCone.hull 𝕜 (F : Set V) ∈ Γ := hτF ▸ hτ
  have hdF : coneDim C = F.card := hd ▸ hτF ▸ coneDim_hull hli
  -- coordinates of `q`
  have hqF : q ∈ Submodule.span 𝕜 (F : Set V) := by
    rw [← span_hull (𝕜 := 𝕜), ← hτF, span_eq_of_coneDim_eq hΓ hτ hd]
    exact hqC
  obtain ⟨c, -, hcq⟩ := Submodule.mem_span_finset.1 hqF
  -- every coordinate is nonzero
  have hc0 := coeff_ne_zero_of_forall_not_mem_span hΓ hq hli hτ' hdF hcq
  -- the face `σ`
  obtain ⟨T, hTF, rfl⟩ := exists_subset_eq_hull_of_le_hull hΓ hli hτ' hσ (hτF ▸ hστ)
  set N := F.filter fun s => c s < 0
  have hNF : N ⊆ F := Finset.filter_subset _ _
  -- reindex the sum
  have hfil : (Γ.filter fun π => PointedCone.hull 𝕜 (T : Set V) ≤ π ∧ π ≤ τ ∧
      q ∈ (τ : Set V) + (Submodule.span 𝕜 (π : Set V) : Set V)) =
      Γ.filter fun π => π ≤ τ ∧ (PointedCone.hull 𝕜 (T : Set V) ≤ π ∧
        q ∈ (τ : Set V) + (Submodule.span 𝕜 (π : Set V) : Set V)) :=
    Finset.filter_congr fun π _ => by tauto
  rw [hfil]
  have key := sum_filter_le_hull_neg_one_pow_eq_sum_powerset hΓ hli hτF hτ
    (fun π => PointedCone.hull 𝕜 (T : Set V) ≤ π ∧
      q ∈ (τ : Set V) + (Submodule.span 𝕜 (π : Set V) : Set V))
  refine (Eq.trans ?_ key).trans ?_
  · congr
  have hfil2 : ∀ P ∈ F.powerset,
      (PointedCone.hull 𝕜 (T : Set V) ≤ PointedCone.hull 𝕜 (P : Set V) ∧
        q ∈ (τ : Set V) + (Submodule.span 𝕜 (PointedCone.hull 𝕜 (P : Set V) : Set V) : Set V)) ↔
      (T ⊆ P ∧ N ⊆ P) := by
    intro P hP
    have hPF : P ⊆ F := Finset.mem_powerset.1 hP
    rw [hull_le_hull_iff hli (Finset.coe_subset.2 hTF) (Finset.coe_subset.2 hPF),
      Finset.coe_subset, span_hull, ← hcq, hτF,
      sum_smul_mem_hull_add_span_iff_of_finset hli (Finset.coe_subset.2 hPF) subset_rfl]
    exact and_congr_right fun _ => filter_neg_subset_iff c
  have hsum : ∑ P ∈ F.powerset with
      (PointedCone.hull 𝕜 (T : Set V) ≤ PointedCone.hull 𝕜 ((P : Finset V) : Set V) ∧
        q ∈ (τ : Set V) + (Submodule.span 𝕜 (PointedCone.hull 𝕜 (P : Set V) : Set V) : Set V)),
        (-1 : ℤ) ^ P.card = if T ∪ N = F then (-1) ^ F.card else 0 := by
    rw [← sum_powerset_filter_subset_and_subset_neg_one_pow hTF hNF, Finset.sum_filter,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun P hP => ?_
    by_cases h : T ⊆ P ∧ N ⊆ P
    · rw [if_pos ((hfil2 P hP).2 h), if_pos h]
    · rw [if_neg (fun h' => h ((hfil2 P hP).1 h')), if_neg h]
  refine (Eq.trans ?_ hsum).trans ?_
  · congr
  -- the right-hand side
  have hneg : -q = ∑ s ∈ F, (-c s) • s := by
    rw [← hcq, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => (neg_smul _ _).symm
  have hiff : -q ∈ (τ : Set V) + (Submodule.span 𝕜
      (PointedCone.hull 𝕜 (T : Set V) : Set V) : Set V) ↔ T ∪ N = F := by
    rw [span_hull, hneg, hτF,
      sum_smul_mem_hull_add_span_iff_of_finset hli (Finset.coe_subset.2 hTF) subset_rfl]
    exact union_filter_neg_eq_iff hTF hc0
  by_cases hTN : T ∪ N = F
  · rw [if_pos hTN, if_pos (hiff.2 hTN), hdF, mul_one]
  · rw [if_neg hTN, if_neg (fun h => hTN (hiff.1 h)), mul_zero]

open Classical in
/-- The Euler relation inside one full-dimensional member `τ`, in a generic direction `q`. -/
theorem sum_filter_le_neg_one_pow (hΓ : IsTriangulation C Γ) {q : V}
    (hqC : q ∈ Submodule.span 𝕜 (C : Set V))
    (hq : ∀ ρ ∈ Γ, coneDim ρ < coneDim C → q ∉ Submodule.span 𝕜 (ρ : Set V))
    {σ τ : PointedCone 𝕜 V} (hσ : σ ∈ Γ) (hτ : τ ∈ Γ) (hd : coneDim τ = coneDim C)
    (hστ : σ ≤ τ) :
    ∑ π ∈ Γ with σ ≤ π ∧ π ≤ τ ∧ q ∈ (τ : Set V) + (Submodule.span 𝕜 (π : Set V) : Set V),
        (-1 : ℤ) ^ coneDim π =
      (-1) ^ coneDim C *
        if -q ∈ (τ : Set V) + (Submodule.span 𝕜 (σ : Set V) : Set V) then 1 else 0 := by
  obtain ⟨S, hS, hli, rfl⟩ := hΓ.simplicial τ hτ
  exact sum_filter_le_neg_one_pow_of_eq_hull hΓ hqC hq (F := hS.toFinset)
    (by rwa [hS.coe_toFinset]) hσ
    (by rw [hS.coe_toFinset]) hτ hd hστ

end Euler

/-- A triangulation `Γ` of `C` with `d = dim C` has a member `τ` of dimension `d` containing a
vector outside the span of every member of dimension `< d` (p. 551). -/
@[enumerative_combinatorics "lem_4_5_p551_generic_vector"]
theorem IsTriangulation.exists_mem_forall_not_mem_span (hΓ : IsTriangulation C Γ)
    {τ : PointedCone 𝕜 V} (hτ : τ ∈ Γ) (hd : coneDim τ = coneDim C) :
    ∃ q ∈ τ, ∀ ρ ∈ Γ, coneDim ρ < coneDim C → q ∉ Submodule.span 𝕜 (ρ : Set V) := by
  classical
  have hspan := span_eq_of_coneDim_eq hΓ hτ hd
  obtain ⟨q, hqτ, hq⟩ := generic_exists_mem_forall_not_mem τ
    (Finset.image (fun ρ : PointedCone 𝕜 V => Submodule.span 𝕜 (ρ : Set V))
      (Γ.filter fun ρ => coneDim ρ < coneDim C))
    (by
      simp only [Finset.mem_image, Finset.mem_filter]
      rintro _ ⟨ρ, ⟨-, hρ⟩, rfl⟩
      by_contra hcon
      push Not at hcon
      have hle : Submodule.span 𝕜 (τ : Set V) ≤ Submodule.span 𝕜 (ρ : Set V) :=
        Submodule.span_le.2 fun x hx => hcon x hx
      rw [hspan] at hle
      have := Submodule.finrank_mono hle
      unfold coneDim at hρ
      omega)
  refine ⟨q, hqτ, fun ρ hρ hlt => hq _ ?_⟩
  exact Finset.mem_image.2 ⟨ρ, Finset.mem_filter.2 ⟨hρ, hlt⟩, rfl⟩

open Classical in
/-- A generic direction `q` at a member `π` of a triangulation enters exactly one member of
dimension `d = dim C` containing `π` when `q ∈ C + span π`, and none otherwise (p. 551). -/
@[enumerative_combinatorics "lem_4_5_p551_generic_tiling"]
theorem IsTriangulation.card_filter_generic (hΓ : IsTriangulation C Γ) {q : V}
    (hq : ∀ ρ ∈ Γ, coneDim ρ < coneDim C → q ∉ Submodule.span 𝕜 (ρ : Set V))
    {π : PointedCone 𝕜 V} (hπ : π ∈ Γ) :
    (Γ.filter fun τ => coneDim τ = coneDim C ∧ π ≤ τ ∧
        q ∈ (τ : Set V) + (Submodule.span 𝕜 (π : Set V) : Set V)).card =
      if q ∈ (C : Set V) + (Submodule.span 𝕜 (π : Set V) : Set V) then 1 else 0 := by
  obtain ⟨P, hPf, hPli, rfl⟩ := hΓ.simplicial _ hπ
  set y : V := ∑ p ∈ hPf.toFinset, p with hy_def
  have hyπ : y ∈ PointedCone.hull 𝕜 P := by
    obtain ⟨δ, hδ, h⟩ :=
      exists_pos_forall_sum_add_smul_mem_hull (𝕜 := 𝕜) hPf (Submodule.zero_mem _)
    simpa using h δ hδ le_rfl
  have hmin : ∀ ρ ∈ Γ, ρ < PointedCone.hull 𝕜 P → y ∉ ρ := by
    have := (hΓ.forall_lt_not_mem_iff hPf hPli hπ (fun _ => (1 : 𝕜))
      (fun _ _ => zero_le_one)).mpr (fun _ _ => zero_lt_one)
    simpa [hy_def] using this
  -- at most one member of the filter
  have hle : (Γ.filter fun τ => coneDim τ = coneDim C ∧ PointedCone.hull 𝕜 P ≤ τ ∧
      q ∈ (τ : Set V) + (Submodule.span 𝕜 (PointedCone.hull 𝕜 P : Set V) : Set V)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro τ₁ h₁ τ₂ h₂
    simp only [Finset.mem_filter] at h₁ h₂
    obtain ⟨hτ₁, hd₁, hπ₁, hq₁⟩ := h₁
    obtain ⟨hτ₂, hd₂, hπ₂, hq₂⟩ := h₂
    obtain ⟨δ₁, hδ₁, e₁⟩ := tiling_exists_pos_forall_mem hPf hπ₁ hq₁
    obtain ⟨δ₂, hδ₂, e₂⟩ := tiling_exists_pos_forall_mem hPf hπ₂ hq₂
    set ε := min δ₁ δ₂
    have hε : 0 < ε := lt_min hδ₁ hδ₂
    have hε2 : 0 < ε / 2 := half_pos hε
    have hε2le : ε / 2 ≤ ε := half_le_self hε.le
    have ha : y + ε • q ∈ τ₁ ⊓ τ₂ :=
      ⟨e₁ ε hε (min_le_left _ _), e₂ ε hε (min_le_right _ _)⟩
    have hb : y + (ε / 2) • q ∈ τ₁ ⊓ τ₂ :=
      ⟨e₁ _ hε2 (hε2le.trans (min_le_left _ _)), e₂ _ hε2 (hε2le.trans (min_le_right _ _))⟩
    have hqs : q ∈ Submodule.span 𝕜 ((τ₁ ⊓ τ₂ : PointedCone 𝕜 V) : Set V) := by
      have hsub := Submodule.sub_mem (Submodule.span 𝕜 ((τ₁ ⊓ τ₂ : PointedCone 𝕜 V) : Set V))
        (Submodule.subset_span ha) (Submodule.subset_span hb)
      have hsm := Submodule.smul_mem _ (2 / ε) hsub
      convert hsm using 1
      rw [add_sub_add_left_eq_sub, ← sub_smul, smul_smul]
      rw [show 2 / ε * (ε - ε / 2) = 1 by field_simp; ring, one_smul]
    have hface₁ := (hΓ.inter_face _ hτ₁ _ hτ₂).1
    have hface₂ := (hΓ.inter_face _ hτ₁ _ hτ₂).2
    have hρ : τ₁ ⊓ τ₂ ∈ Γ := hΓ.face_mem _ hτ₁ _ hface₁
    have hdim : coneDim (τ₁ ⊓ τ₂) = coneDim C := by
      by_contra hne
      exact hq _ hρ (lt_of_le_of_ne (coneDim_le_of_mem_triang hΓ hρ) hne) hqs
    have h1 := eq_of_isFaceOf_of_coneDim_eq hface₁ (hdim.trans hd₁.symm)
    have h2 := eq_of_isFaceOf_of_coneDim_eq hface₂ (hdim.trans hd₂.symm)
    rw [← h1, h2]
  split_ifs with hqC
  · refine le_antisymm hle (Finset.card_pos.mpr ?_)
    -- a full-dimensional member entered by `q`
    obtain ⟨δC, hδC, eC⟩ := tiling_exists_pos_forall_mem hPf
      (show PointedCone.hull 𝕜 P ≤ C from le_of_mem_triang hΓ hπ) hqC
    obtain ⟨δ, hδ, e⟩ := exists_pos_forall_finset (𝕜 := 𝕜) (Γ.filter fun ρ => y ∉ ρ)
      (fun ρ ε => y + ε • q ∉ ρ) (fun ρ hρ => by
        simp only [Finset.mem_filter] at hρ
        exact exists_pos_forall_add_smul_not_mem
          (dualFG_of_isSimplicial (hΓ.simplicial _ hρ.1)) hρ.2 q)
    set ε := min δ δC
    have hε : 0 < ε := lt_min hδ hδC
    have hmemC : y + ε • q ∈ (C : Set V) := eC ε hε (min_le_right _ _)
    rw [← hΓ.cover] at hmemC
    simp only [Set.mem_iUnion, SetLike.mem_coe] at hmemC
    obtain ⟨ρ, hρ, hmemρ⟩ := hmemC
    have hyρ : y ∈ ρ := by
      by_contra hn
      exact e ε hε (min_le_left _ _) ρ (Finset.mem_filter.mpr ⟨hρ, hn⟩) hmemρ
    have hπρ := hΓ.le_of_mem_of_forall_lt_not_mem hπ hyπ hmin hρ hyρ
    obtain ⟨τ, hτ, hρτ, hdτ⟩ := exists_le_coneDim_eq hΓ hρ
    refine ⟨τ, Finset.mem_filter.mpr ⟨hτ, hdτ, hπρ.trans hρτ, ?_⟩⟩
    refine Set.mem_add.mpr ⟨ε⁻¹ • (y + ε • q), τ.smul_mem (inv_nonneg.mpr hε.le) (hρτ hmemρ),
      -(ε⁻¹ • y), Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hyπ)), ?_⟩
    rw [smul_add, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
    abel
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro τ hτ ⟨-, -, hqτ⟩
    obtain ⟨t, ht, p, hp, rfl⟩ := Set.mem_add.mp hqτ
    exact hqC (Set.add_mem_add (le_of_mem_triang hΓ hτ ht) hp)

open Classical in
/-- The Euler relation in a generic direction: for `q ∈ span C` outside the span of every member
of dimension `< d`,
`∑_{π ∈ Γ, σ ⊆ π} (-1)^{dim π} [q ∈ C + span π] = (-1)^d [-q ∈ C + span σ]` (p. 551). -/
@[enumerative_combinatorics "lem_4_5_p551_euler_generic"]
theorem IsTriangulation.sum_neg_one_pow_generic (hΓ : IsTriangulation C Γ) {q : V}
    (hqC : q ∈ Submodule.span 𝕜 (C : Set V))
    (hq : ∀ ρ ∈ Γ, coneDim ρ < coneDim C → q ∉ Submodule.span 𝕜 (ρ : Set V))
    {σ : PointedCone 𝕜 V} (hσ : σ ∈ Γ) :
    ∑ π ∈ Γ with σ ≤ π, (-1 : ℤ) ^ coneDim π *
        (if q ∈ (C : Set V) + (Submodule.span 𝕜 (π : Set V) : Set V) then 1 else 0) =
      (-1) ^ coneDim C *
        (if -q ∈ (C : Set V) + (Submodule.span 𝕜 (σ : Set V) : Set V) then 1 else 0) := by
  have hq' : ∀ ρ ∈ Γ, coneDim ρ < coneDim C → -q ∉ Submodule.span 𝕜 (ρ : Set V) :=
    fun ρ hρ hd h => hq ρ hρ hd (by simpa using Submodule.neg_mem _ h)
  have step1 : ∀ π ∈ Γ.filter (σ ≤ ·), (-1 : ℤ) ^ coneDim π *
      (if q ∈ (C : Set V) + (Submodule.span 𝕜 (π : Set V) : Set V) then 1 else 0) =
      ∑ τ ∈ Γ with coneDim τ = coneDim C ∧ π ≤ τ ∧
        q ∈ (τ : Set V) + (Submodule.span 𝕜 (π : Set V) : Set V), (-1 : ℤ) ^ coneDim π := by
    intro π hπ
    rw [Finset.sum_const, nsmul_eq_mul, hΓ.card_filter_generic hq (Finset.mem_filter.1 hπ).1]
    push_cast
    ring
  rw [Finset.sum_congr rfl step1,
    Finset.sum_comm' (t' := Γ.filter fun τ => coneDim τ = coneDim C ∧ σ ≤ τ)
      (s' := fun τ => Γ.filter fun π => σ ≤ π ∧ π ≤ τ ∧
        q ∈ (τ : Set V) + (Submodule.span 𝕜 (π : Set V) : Set V))]
  · have key : ∀ τ ∈ Γ.filter (fun τ => coneDim τ = coneDim C ∧ σ ≤ τ),
        ∑ π ∈ Γ with σ ≤ π ∧ π ≤ τ ∧
          q ∈ (τ : Set V) + (Submodule.span 𝕜 (π : Set V) : Set V), (-1 : ℤ) ^ coneDim π =
        (-1 : ℤ) ^ coneDim C *
          if -q ∈ (τ : Set V) + (Submodule.span 𝕜 (σ : Set V) : Set V) then 1 else 0 := by
      intro τ hτ
      rw [Finset.mem_filter] at hτ
      exact sum_filter_le_neg_one_pow hΓ hqC hq hσ hτ.1 hτ.2.1 hτ.2.2
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_filter]
    simp only [and_assoc]
    rw [hΓ.card_filter_generic hq' hσ]
    push_cast
    rfl
  · intro π τ
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hπ, hσπ⟩, hτ, hd, hπτ, hqτ⟩
      exact ⟨⟨hπ, hσπ, hπτ, hqτ⟩, hτ, hd, hσπ.trans hπτ⟩
    · rintro ⟨⟨hπ, hσπ, hπτ, hqτ⟩, hτ, hd, -⟩
      exact ⟨⟨hπ, hσπ⟩, hτ, hd, hπτ, hqτ⟩

/-- For an interior face `σ ∈ Γ°` of a triangulation of a polyhedral cone `C`,
`C + span σ = span C` (p. 551). -/
@[enumerative_combinatorics "lem_4_5_p551_interior_span"]
theorem add_span_eq_span_of_mem_triangInterior
    (hC : C.DualFG (LinearMap.id : Module.Dual 𝕜 V →ₗ[𝕜] Module.Dual 𝕜 V))
    (hΓ : IsTriangulation C Γ) {σ : PointedCone 𝕜 V} (hσ : σ ∈ triangInterior C Γ) :
    (C : Set V) + (Submodule.span 𝕜 (σ : Set V) : Set V) = Submodule.span 𝕜 (C : Set V) := by
  classical
  have hσΓ : σ ∈ Γ := (Finset.mem_sdiff.1 hσ).1
  have hσC : σ ≤ C := le_of_mem_triang hΓ hσΓ
  have hnb : ¬ (σ : Set V) ⊆ coneBoundary C := fun h =>
    (Finset.mem_sdiff.1 hσ).2 (Finset.mem_filter.2 ⟨hσΓ, h⟩)
  obtain ⟨y, hyσ, hyb⟩ := Set.not_subset.1 hnb
  have hyC : y ∈ C := hσC hyσ
  rw [coneBoundary_eq_biUnion_isFaceOf_ne hC] at hyb
  simp only [Set.mem_iUnion, not_exists] at hyb
  obtain ⟨s, hs⟩ := hC
  have hnn : ∀ w ∈ s, ∀ x ∈ C, 0 ≤ w x := fun w hw x hx => by
    rw [← hs] at hx
    exact PointedCone.mem_dual.1 hx hw
  have hzero : ∀ w ∈ s, w y = 0 → ∀ x ∈ C, w x = 0 := by
    intro w hw hwy x hx
    obtain ⟨F, hF, hFm⟩ := exists_isFaceOf_ker (D := C) (w := w) (hnn w hw)
    have hFC : F = C := by
      by_contra hne
      exact hyb F hF hne ((hFm y).2 ⟨hyC, hwy⟩)
    subst hFC
    exact ((hFm x).1 hx).2
  have hspan : ∀ w ∈ s, w y = 0 → ∀ v ∈ Submodule.span 𝕜 (C : Set V), w v = 0 :=
    fun w hw hwy v hv => Submodule.span_le (p := LinearMap.ker w).2 (hzero w hw hwy) hv
  ext v
  constructor
  · rintro ⟨c, hc, p, hp, rfl⟩
    exact Submodule.add_mem _ (Submodule.subset_span hc)
      (Submodule.span_mono (fun x hx => hσC hx) hp)
  · intro hv
    have hloc : ∀ w ∈ s, ∃ δ > (0 : 𝕜), ∀ ε, 0 < ε → ε ≤ δ → 0 ≤ w (y + ε • v) := by
      intro w hw
      rcases (hnn w hw y hyC).lt_or_eq with hpos | hz
      · obtain ⟨δ, hδ, h⟩ := exists_pos_forall_add_mul_pos (w v) hpos
        exact ⟨δ, hδ, fun ε hε hεδ => by simpa using (h ε hε hεδ).le⟩
      · refine ⟨1, one_pos, fun ε _ _ => ?_⟩
        rw [map_add, map_smul, smul_eq_mul, ← hz, hspan w hw hz.symm v hv]
        simp
    obtain ⟨δ, hδ, h⟩ := exists_pos_forall_finset s
      (fun w ε => 0 ≤ w (y + ε • v)) hloc
    have hmem : y + δ • v ∈ C := by
      rw [← hs]
      exact PointedCone.mem_dual.2 fun w hw => h δ hδ le_rfl w hw
    refine ⟨δ⁻¹ • (y + δ • v), C.smul_mem (inv_nonneg.2 hδ.le) hmem, (-δ⁻¹) • y,
      Submodule.smul_mem _ _ (Submodule.subset_span hyσ), ?_⟩
    rw [smul_add, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul, neg_smul]
    simp

section Euler

/-- A triangulation has a member of full dimension containing a generic vector. -/
theorem exists_coneDim_eq_and_exists_mem_forall_not_mem_span (hΓ : IsTriangulation C Γ) :
    ∃ τ ∈ Γ, coneDim τ = coneDim C ∧
      ∃ q ∈ τ, ∀ ρ ∈ Γ, coneDim ρ < coneDim C → q ∉ Submodule.span 𝕜 (ρ : Set V) := by
  obtain ⟨ρ, hρ⟩ := nonempty_of_isTriangulation hΓ
  obtain ⟨τ, hτ, -, hd⟩ := exists_le_coneDim_eq hΓ hρ
  exact ⟨τ, hτ, hd, hΓ.exists_mem_forall_not_mem_span hτ hd⟩

open Classical in
/-- For a generic vector `q ∈ C`, the alternating sum over the members containing `σ` is
`(-1)^{dim C} [-q ∈ C + span σ]`. -/
theorem sum_filter_le_neg_one_pow_eq_of_generic (hΓ : IsTriangulation C Γ) {q : V} (hqC : q ∈ C)
    (hq : ∀ ρ ∈ Γ, coneDim ρ < coneDim C → q ∉ Submodule.span 𝕜 (ρ : Set V))
    {σ : PointedCone 𝕜 V} (hσ : σ ∈ Γ) :
    ∑ τ ∈ Γ with σ ≤ τ, (-1 : ℤ) ^ coneDim τ =
      (-1) ^ coneDim C *
        (if -q ∈ (C : Set V) + (Submodule.span 𝕜 (σ : Set V) : Set V) then 1 else 0) := by
  rw [← hΓ.sum_neg_one_pow_generic (Submodule.subset_span hqC) hq hσ]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [if_pos (Set.mem_add.2 ⟨q, hqC, 0, Submodule.zero_mem _, add_zero q⟩), mul_one]

end Euler

open Classical in
/-- The Euler relation at an interior face: `∑_{τ ∈ Γ, σ ⊆ τ} (-1)^{dim τ} = (-1)^{dim C}` for
`σ ∈ Γ°` (p. 551). -/
@[enumerative_combinatorics "lem_4_5_p551_euler_interior"]
theorem sum_neg_one_pow_of_mem_triangInterior
    (hC : C.DualFG (LinearMap.id : Module.Dual 𝕜 V →ₗ[𝕜] Module.Dual 𝕜 V))
    (hΓ : IsTriangulation C Γ) {σ : PointedCone 𝕜 V} (hσ : σ ∈ triangInterior C Γ) :
    ∑ τ ∈ Γ with σ ≤ τ, (-1 : ℤ) ^ coneDim τ = (-1) ^ coneDim C := by
  obtain ⟨τ, hτ, -, q, hqτ, hq⟩ := exists_coneDim_eq_and_exists_mem_forall_not_mem_span hΓ
  have hqC : q ∈ C := le_of_mem_triang hΓ hτ hqτ
  have hσΓ : σ ∈ Γ := (Finset.mem_sdiff.1 hσ).1
  have hmem : -q ∈ (C : Set V) + (Submodule.span 𝕜 (σ : Set V) : Set V) := by
    rw [add_span_eq_span_of_mem_triangInterior hC hΓ hσ]
    exact Submodule.neg_mem _ (Submodule.subset_span hqC)
  rw [sum_filter_le_neg_one_pow_eq_of_generic hΓ hqC hq hσΓ, if_pos hmem, mul_one]

open Classical in
/-- The Euler relation at a boundary face: `∑_{τ ∈ Γ, σ ⊆ τ} (-1)^{dim τ} = 0` for `σ ∈ ∂Γ`
(p. 551). -/
@[enumerative_combinatorics "lem_4_5_p551_euler_boundary"]
theorem sum_neg_one_pow_of_mem_triangBoundary
    (hC : C.DualFG (LinearMap.id : Module.Dual 𝕜 V →ₗ[𝕜] Module.Dual 𝕜 V))
    (hΓ : IsTriangulation C Γ) {σ : PointedCone 𝕜 V} (hσ : σ ∈ triangBoundary C Γ) :
    ∑ τ ∈ Γ with σ ≤ τ, (-1 : ℤ) ^ coneDim τ = 0 := by
  obtain ⟨hσΓ, hσb⟩ := Finset.mem_filter.1 hσ
  obtain ⟨T, hTfin, -, hTσ⟩ := hΓ.simplicial σ hσΓ
  -- the sum of the generators of `σ` lies in a facet `F` of `C`, which then contains `σ`
  have hTsub : T ⊆ (σ : Set V) := hTσ ▸ PointedCone.subset_hull
  have hyσ : ∑ t ∈ hTfin.toFinset, t ∈ σ :=
    Submodule.sum_mem _ fun t ht => hTsub (hTfin.mem_toFinset.1 ht)
  have hyb := hσb hyσ
  simp only [coneBoundary, Set.mem_iUnion] at hyb
  obtain ⟨F, hF, hFd, hyF⟩ := hyb
  have hσC : σ ≤ C := le_of_mem_triang hΓ hσΓ
  have hTF : ∀ t ∈ T, t ∈ F := fun t ht =>
    hF.mem_of_sum_mem (f := fun i : hTfin.toFinset => (i : V))
      (fun i => hσC (hTsub (hTfin.mem_toFinset.1 i.2)))
      (by rwa [Finset.sum_coe_sort hTfin.toFinset (fun t => t)])
      ⟨t, hTfin.mem_toFinset.2 ht⟩
  have hσF : σ ≤ F := hTσ ▸ Submodule.span_le.2 hTF
  -- a functional of `C` vanishing on `F` but not on `C`
  obtain ⟨s, hs⟩ := hC
  have hFeq := coe_eq_of_isFaceOf_dual hs hF
  have hwC : ∀ w ∈ s, ∀ x ∈ C, 0 ≤ w x := fun w hw x hx => by
    rw [← hs] at hx
    exact PointedCone.mem_dual.1 hx hw
  obtain ⟨w, hws, hwF, c, hcC, hwc⟩ :
      ∃ w ∈ s, (∀ x ∈ F, w x = 0) ∧ ∃ c ∈ C, w c ≠ 0 := by
    by_contra h
    push Not at h
    have hCF : C ≤ F := by
      intro x hx
      rw [← SetLike.mem_coe, hFeq]
      exact ⟨hx, fun w hw hwF => h w hw hwF x hx⟩
    have : F = C := le_antisymm hF.le hCF
    rw [this] at hFd
    omega
  -- `w` vanishes on `span σ`
  have hwσ : Submodule.span 𝕜 (σ : Set V) ≤ LinearMap.ker w :=
    Submodule.span_le.2 fun x hx => LinearMap.mem_ker.2 (hwF x (hσF hx))
  -- a generic vector `q` in a full-dimensional member `τ`, with `w q > 0`
  obtain ⟨τ, hτ, hd, q, hqτ, hq⟩ := exists_coneDim_eq_and_exists_mem_forall_not_mem_span hΓ
  have hτC : τ ≤ C := le_of_mem_triang hΓ hτ
  have hqC : q ∈ C := hτC hqτ
  have hwq : 0 < w q := by
    refine lt_of_le_of_ne (hwC w hws q hqC) fun hwq0 => ?_
    obtain ⟨τ', hτ'F, hτ'⟩ :=
      exists_isFaceOf_ker (D := τ) (w := w) fun x hx => hwC w hws x (hτC hx)
    have hτ'Γ : τ' ∈ Γ := hΓ.face_mem τ hτ τ' hτ'F
    have hne : τ' ≠ τ := by
      intro heq
      have hker : Submodule.span 𝕜 (τ : Set V) ≤ LinearMap.ker w :=
        Submodule.span_le.2 fun x hx =>
          LinearMap.mem_ker.2 ((hτ' x).1 (heq ▸ hx)).2
      rw [span_eq_of_coneDim_eq hΓ hτ hd] at hker
      exact hwc (LinearMap.mem_ker.1 (hker (Submodule.subset_span hcC)))
    have hlt := coneDim_lt_of_isFaceOf_ne hτ'F hne
    exact hq τ' hτ'Γ (hd ▸ hlt)
      (Submodule.subset_span ((hτ' q).2 ⟨hqτ, hwq0.symm⟩))
  have hnot : -q ∉ (C : Set V) + (Submodule.span 𝕜 (σ : Set V) : Set V) := by
    intro hmem
    obtain ⟨x, hx, p, hp, hxp⟩ := Set.mem_add.1 hmem
    have h1 : w (-q) = w x := by
      rw [← hxp, map_add, LinearMap.mem_ker.1 (hwσ hp), add_zero]
    rw [map_neg] at h1
    linarith [hwC w hws x hx]
  rw [sum_filter_le_neg_one_pow_eq_of_generic hΓ hqC hq hσΓ, if_neg hnot, mul_zero]

/-- **Lemma 4.5.2**, `μ(σ, 1̂) = (-1)^{d - dim σ + 1}` for `σ ∈ Γ°` (p. 551). -/
@[enumerative_combinatorics "lem_4_5_2c"]
theorem mu_triangHat_top_of_mem_triangInterior
    (hC : C.DualFG (LinearMap.id : Module.Dual 𝕜 V →ₗ[𝕜] Module.Dual 𝕜 V))
    (hs : (C : ConvexCone 𝕜 V).Salient) (hΓ : IsTriangulation C Γ) {σ : {σ // σ ∈ Γ}}
    (hσ : σ.1 ∈ triangInterior C Γ) :
    mu ℤ (TriangHat.of σ) ⊤ = (-1) ^ (coneDim C - coneDim σ.1 + 1) := by
  classical
  rw [mu_top_eq_neg_sum hC hs hΓ σ,
    show (∑ π ∈ Γ with σ.1 ≤ π, (-1 : ℤ) ^ coneDim π) = (-1) ^ coneDim C by
      convert sum_neg_one_pow_of_mem_triangInterior hC hΓ hσ]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (coneDim_le_of_mem_triang hΓ σ.2)
  rw [hk, Nat.add_sub_cancel_left, pow_add (-1 : ℤ) (coneDim σ.1) k, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul]
  norm_num [pow_succ]

/-- **Lemma 4.5.2**, `μ(σ, 1̂) = 0` for `σ ∈ ∂Γ` (p. 551). -/
@[enumerative_combinatorics "lem_4_5_2d"]
theorem mu_triangHat_top_of_mem_triangBoundary
    (hC : C.DualFG (LinearMap.id : Module.Dual 𝕜 V →ₗ[𝕜] Module.Dual 𝕜 V))
    (hs : (C : ConvexCone 𝕜 V).Salient) (hΓ : IsTriangulation C Γ) {σ : {σ // σ ∈ Γ}}
    (hσ : σ.1 ∈ triangBoundary C Γ) :
    mu ℤ (TriangHat.of σ) ⊤ = 0 := by
  classical
  rw [mu_top_eq_neg_sum hC hs hΓ σ,
    show (∑ π ∈ Γ with σ.1 ≤ π, (-1 : ℤ) ^ coneDim π) = 0 by
      convert sum_neg_one_pow_of_mem_triangBoundary hC hΓ hσ]
  simp

end General

end EnumerativeCombinatorics
