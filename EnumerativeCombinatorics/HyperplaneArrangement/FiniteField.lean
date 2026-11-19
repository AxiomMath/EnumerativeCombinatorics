/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.HyperplaneArrangement.Regions
public import EnumerativeCombinatorics.IncidenceAlgebra.MoebiusInversion

/-!
# The finite field method (Section 3.11.4)

Good reduction of arrangements defined over `ℤ` (Proposition 3.11.9) and the finite field method
`χ_A(q) = #(F_q^n − ⋃_{H ∈ A_q} H)` (Theorem 3.11.10), from Stanley, *Enumerative Combinatorics*
Vol. 1, pp. 328-330. The Shi arrangement, the method's main example, is in
`EnumerativeCombinatorics.HyperplaneArrangement.Shi`.

The book works over `ℚ` and `F_q`; the statements here hold over any field of characteristic
zero and any (finite) field of characteristic `p`.
-/

@[expose] public section

universe u

namespace EnumerativeCombinatorics

open Module Polynomial Finset

/-! ### Linear algebra (p. 329) -/

/-- A matrix of rank at least `t` has `t` linearly independent rows. -/
theorem exists_linearIndependent_rows_of_le_rank {K : Type*} [Field K] {m l : Type*} [Finite m]
    [Fintype l] (M : Matrix m l K) {t : ℕ} (ht : t ≤ M.rank) :
    ∃ f : Fin t → m, LinearIndependent K (fun k => M (f k)) := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K M.row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = M.rank := by
    rw [M.rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hli]
  let e : Fin t ↪ κ := (Fin.castLEEmb (hcard ▸ ht)).trans (Fintype.equivFin κ).symm.toEmbedding
  exact ⟨a ∘ e, hli.comp e e.injective⟩

/-- **Rank and minors** (p. 329): for any matrix `M` over a field, `rank M ≥ t` if and only if
some `t × t` submatrix of `M` has nonzero determinant. -/
@[enumerative_combinatorics "lem_3_11_p329_rank_minor"]
theorem le_rank_iff_exists_det_submatrix_ne_zero {K : Type*} [Field K] {m l : Type*} [Finite m]
    [Fintype l] (M : Matrix m l K) (t : ℕ) :
    t ≤ M.rank ↔ ∃ (f : Fin t → m) (g : Fin t → l), (M.submatrix f g).det ≠ 0 := by
  constructor
  · intro ht
    obtain ⟨f, hf⟩ := exists_linearIndependent_rows_of_le_rank M ht
    set N : Matrix (Fin t) l K := M.submatrix f id
    have hNr : N.rank = t := by
      rw [LinearIndependent.rank_matrix (M := N) hf, Fintype.card_fin]
    have hNt : t ≤ N.transpose.rank := by rw [Matrix.rank_transpose, hNr]
    obtain ⟨g, hg⟩ := exists_linearIndependent_rows_of_le_rank N.transpose hNt
    set Q : Matrix (Fin t) (Fin t) K := N.transpose.submatrix g id
    have hQ : IsUnit Q := Matrix.linearIndependent_rows_iff_isUnit.1 hg
    refine ⟨f, g, ?_⟩
    have hMQ : M.submatrix f g = Q.transpose := by ext i j; rfl
    rw [hMQ, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det Q).1 hQ |>.ne_zero
  · rintro ⟨f, g, h⟩
    have hU : IsUnit (M.submatrix f g) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
    have := Matrix.rank_of_isUnit _ hU
    rw [Fintype.card_fin] at this
    exact this ▸ Matrix.rank_submatrix_le M f g

namespace IntArrangement

variable {n : ℕ} {ι : Type*} [Fintype ι] (D : IntArrangement n ι) (K : Type*) [Field K]

/-- The coefficient matrix `[α_i]_{i ∈ S}` over `K` of the equations indexed by `S`. -/
def coeffMatrix (S : Finset ι) : Matrix S (Fin n) K := Matrix.of fun i j => (D.α i j : K)

/-- The augmented matrix `[α_i | a_i]_{i ∈ S}` over `K` of the equations indexed by `S`. -/
def augMatrix (S : Finset ι) : Matrix S (Fin n ⊕ Unit) K :=
  Matrix.of fun i => Sum.elim (fun j => (D.α i j : K)) fun _ => (D.a i : K)

/-- The intersection `⋂_{i ∈ S} H_i` over `K` of the flats `α_i · x = a_i`, `i ∈ S`. -/
def flatOver (S : Finset ι) : AffineSubspace K (Fin n → K) := S.inf (D.hyperplaneOver K)

/-- A point lies on `⋂_{i ∈ S} H_i` if and only if it solves the system `[α_i]_{i ∈ S} x = a`. -/
theorem mem_flatOver_iff_mulVec_eq (S : Finset ι) (x : Fin n → K) :
    x ∈ D.flatOver K S ↔ (D.coeffMatrix K S).mulVec x = fun i : S => (D.a i : K) := by
  rw [flatOver, Finset.inf_eq_iInf]
  simp only [AffineSubspace.mem_iInf_iff, funext_iff, Subtype.forall]
  refine forall₂_congr fun i _ => ?_
  change D.functional K i x = _ ↔ _
  rw [functional_apply]
  rfl

/-- The columns of the augmented matrix `[α_i | a_i]_{i ∈ S}` are those of the coefficient matrix
followed by the column of constants `a_i`. -/
theorem col_augMatrix (S : Finset ι) :
    (D.augMatrix K S).col = Sum.elim (D.coeffMatrix K S).col fun _ i => (D.a i : K) := by
  ext (j | j) i <;> rfl

/-- **Consistency criterion** (p. 329, (3.48)): over any field, `⋂_{i ∈ S} H_i ≠ ∅` if and only
if the augmented matrix `[α_i | a_i]_{i ∈ S}` and the coefficient matrix `[α_i]_{i ∈ S}` have the
same rank. -/
@[enumerative_combinatorics "lem_3_11_p329_nonempty_rank"]
theorem nonempty_flatOver_iff_rank_eq (S : Finset ι) :
    ((D.flatOver K S : AffineSubspace K (Fin n → K)) : Set (Fin n → K)).Nonempty ↔
      (D.augMatrix K S).rank = (D.coeffMatrix K S).rank := by
  set b : S → K := fun i => (D.a i : K)
  have hne : ((D.flatOver K S : AffineSubspace K (Fin n → K)) : Set (Fin n → K)).Nonempty ↔
      b ∈ Submodule.span K (Set.range (D.coeffMatrix K S).col) := by
    rw [← Matrix.range_mulVecLin]
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, (D.mem_flatOver_iff_mulVec_eq K S x).1 hx⟩,
      fun ⟨x, hx⟩ => ⟨x, (D.mem_flatOver_iff_mulVec_eq K S x).2 hx⟩⟩
  set C := Submodule.span K (Set.range (D.coeffMatrix K S).col)
  have haug : Submodule.span K (Set.range (D.augMatrix K S).col) = C ⊔ K ∙ b := by
    rw [col_augMatrix, Set.Sum.elim_range, Submodule.span_union, Set.range_const]
  rw [hne, Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, haug]
  constructor
  · intro h
    rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 h)]
  · intro h
    have := Submodule.eq_of_le_of_finrank_eq (le_sup_left : C ≤ C ⊔ K ∙ b) h.symm
    exact (Submodule.span_singleton_le_iff_mem _ _).1 (this ▸ le_sup_right)

/-- **Dimension of an intersection** (p. 329): if `⋂_{i ∈ S} H_i ≠ ∅`, its dimension is
`n − rank [α_i]_{i ∈ S}`. -/
@[enumerative_combinatorics "lem_3_11_p329_dim_flat_rank"]
theorem finrank_direction_flatOver (S : Finset ι)
    (hS : ((D.flatOver K S : AffineSubspace K (Fin n → K)) : Set (Fin n → K)).Nonempty) :
    finrank K (D.flatOver K S).direction = n - (D.coeffMatrix K S).rank := by
  obtain ⟨p, hp⟩ := hS
  have hdir : (D.flatOver K S).direction = LinearMap.ker (D.coeffMatrix K S).mulVecLin := by
    ext v
    rw [← AffineSubspace.vadd_mem_iff_mem_direction v hp, LinearMap.mem_ker,
      mem_flatOver_iff_mulVec_eq, Matrix.mulVecLin_apply, vadd_eq_add, Matrix.mulVec_add,
      (D.mem_flatOver_iff_mulVec_eq K S p).1 hp]
    simp
  have := LinearMap.finrank_range_add_finrank_ker (D.coeffMatrix K S).mulVecLin
  rw [Module.finrank_fin_fun K] at this
  rw [hdir, Matrix.rank]
  omega

/-! #### Good reduction (proof of Proposition 3.11.9) -/

/-- An integer `d ≠ 0` with `|d| < p` does not vanish in a ring of characteristic `p`. -/
theorem goodReduction_intCast_ne_zero {R : Type*} [AddGroupWithOne R] {p : ℕ} [CharP R p]
    {d : ℤ} (hd : d ≠ 0) (hdp : d.natAbs < p) : (d : R) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff R p, Int.natCast_dvd]
  intro h
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hd) h) (not_le.2 hdp)

/-- The minors of an integer matrix are bounded in absolute value. -/
theorem goodReduction_exists_minor_bound {m l : Type*} [Finite m] [Finite l]
    (M : Matrix m l ℤ) : ∃ B : ℕ, ∀ (t : ℕ) (f : Fin t → m) (g : Fin t → l),
      (M.submatrix f g).det.natAbs ≤ B := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite l
  refine ⟨∑ t ∈ Finset.range (Fintype.card l + 1), ∑ f : Fin t → m, ∑ g : Fin t → l,
    (M.submatrix f g).det.natAbs, fun t f g => ?_⟩
  by_cases ht : t ≤ Fintype.card l
  · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le ht)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ f))
    exact Finset.single_le_sum (f := fun g' => (M.submatrix f g').det.natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
  · obtain ⟨x, y, hxy, hg⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt g (by simpa using not_le.1 ht)
    rw [Matrix.det_zero_of_column_eq hxy fun k => by simp [hg]]
    simp

/-- A minor of the image of an integer matrix in a commutative ring `E` is the image in `E` of the
corresponding integer minor. -/
theorem det_submatrix_map_intCast {m l : Type*} (M : Matrix m l ℤ) (E : Type*) [CommRing E]
    {t : ℕ} (f : Fin t → m) (g : Fin t → l) :
    ((M.map (Int.cast : ℤ → E)).submatrix f g).det = ((M.submatrix f g).det : E) := by
  rw [Matrix.submatrix_map]
  exact ((Int.castRingHom E).map_det _).symm

/-- An integer matrix whose minors are smaller than `p` in absolute value has the same rank over
a field of characteristic zero and over a field of characteristic `p`. -/
theorem goodReduction_rank_map_eq {m l : Type*} [Finite m] [Fintype l] (M : Matrix m l ℤ)
    (K F : Type*) [Field K] [CharZero K] [Field F] {p : ℕ} [CharP F p]
    (hM : ∀ (t : ℕ) (f : Fin t → m) (g : Fin t → l), (M.submatrix f g).det.natAbs < p) :
    (M.map (Int.cast : ℤ → K)).rank = (M.map (Int.cast : ℤ → F)).rank := by
  have key : ∀ t, t ≤ (M.map (Int.cast : ℤ → K)).rank ↔
      t ≤ (M.map (Int.cast : ℤ → F)).rank := by
    intro t
    simp only [le_rank_iff_exists_det_submatrix_ne_zero]
    refine exists₂_congr fun f g => ?_
    rw [det_submatrix_map_intCast, det_submatrix_map_intCast, Int.cast_ne_zero]
    exact ⟨fun hd => goodReduction_intCast_ne_zero hd (hM t f g),
      fun h hd => h (by rw [hd, Int.cast_zero])⟩
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)

/-- The coefficient matrix over `K` is the image of the integer matrix `[α_i]_{i ∈ S}`. -/
theorem coeffMatrix_eq_map (S : Finset ι) :
    D.coeffMatrix K S = (Matrix.of fun (i : S) j => D.α i j).map (Int.cast : ℤ → K) := rfl

/-- The augmented matrix over `K` is the image of the integer matrix `[α_i | a_i]_{i ∈ S}`. -/
theorem augMatrix_eq_map (S : Finset ι) :
    D.augMatrix K S = (Matrix.of fun (i : S) => Sum.elim (D.α i) fun _ => D.a i).map
      (Int.cast : ℤ → K) := by
  ext i (j | j) <;> rfl

/-- A nonempty `⋂_{i ∈ S} H_i` lies in `H_i` if and only if adding `i` to `S` keeps the
intersection nonempty and the coefficient rank unchanged. -/
theorem goodReduction_nonempty_le_iff [DecidableEq ι] (S : Finset ι) (i : ι) :
    (((D.flatOver K S : AffineSubspace K (Fin n → K)) : Set (Fin n → K)).Nonempty ∧
        D.flatOver K S ≤ D.hyperplaneOver K i) ↔
      (((D.flatOver K S : AffineSubspace K (Fin n → K)) : Set (Fin n → K)).Nonempty ∧
        ((D.flatOver K (insert i S) : AffineSubspace K (Fin n → K)) :
          Set (Fin n → K)).Nonempty ∧
        (D.coeffMatrix K (insert i S)).rank = (D.coeffMatrix K S).rank) := by
  have hins : D.flatOver K (insert i S) = D.hyperplaneOver K i ⊓ D.flatOver K S :=
    Finset.inf_insert
  have hrk : ∀ T, (D.coeffMatrix K T).rank ≤ n := fun T =>
    (Matrix.rank_le_card_width _).trans (by simp)
  constructor
  · rintro ⟨hne, hle⟩
    have heq : D.flatOver K (insert i S) = D.flatOver K S := hins.trans (inf_eq_right.2 hle)
    have hne' : ((D.flatOver K (insert i S) : AffineSubspace K (Fin n → K)) :
        Set (Fin n → K)).Nonempty := by rwa [heq]
    refine ⟨hne, hne', ?_⟩
    have h1 := D.finrank_direction_flatOver K _ hne'
    have h2 := D.finrank_direction_flatOver K S hne
    rw [heq] at h1
    have := hrk (insert i S)
    have := hrk S
    omega
  · rintro ⟨hne, hne', hr⟩
    refine ⟨hne, ?_⟩
    have hle : D.flatOver K (insert i S) ≤ D.flatOver K S := hins ▸ inf_le_right
    have hd : (D.flatOver K (insert i S)).direction = (D.flatOver K S).direction :=
      Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
        (by rw [D.finrank_direction_flatOver K _ hne', D.finrank_direction_flatOver K _ hne, hr])
    have heq := AffineSubspace.ext_of_direction_eq hd
      (hne'.mono fun _ hx => ⟨hx, hle hx⟩)
    rw [← heq, hins]
    exact inf_le_left

/-- The index sets `S` that are "closed" (`⋂_{i ∈ S} H_i ≠ ∅` and `S` is the set of all `i` with
`⋂_{i ∈ S} H_i ⊆ H_i`) are determined by the ranks of the coefficient and augmented matrices. -/
theorem goodReduction_closed_iff [DecidableEq ι] (S : Finset ι) :
    ((((D.flatOver K S : AffineSubspace K (Fin n → K)) : Set (Fin n → K)).Nonempty ∧
        ∀ i, (D.flatOver K S ≤ D.hyperplaneOver K i ↔ i ∈ S))) ↔
      ((D.augMatrix K S).rank = (D.coeffMatrix K S).rank ∧ ∀ i,
        (((D.augMatrix K S).rank = (D.coeffMatrix K S).rank ∧
          (D.augMatrix K (insert i S)).rank = (D.coeffMatrix K (insert i S)).rank ∧
          (D.coeffMatrix K (insert i S)).rank = (D.coeffMatrix K S).rank) ↔ i ∈ S)) := by
  simp only [← nonempty_flatOver_iff_rank_eq, ← goodReduction_nonempty_le_iff]
  constructor
  · rintro ⟨hne, h⟩
    exact ⟨hne, fun i => ⟨fun h' => (h i).1 h'.2, fun h' => ⟨hne, (h i).2 h'⟩⟩⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, fun i => ⟨fun h' => (h i).1 ⟨hne, h'⟩, fun h' => ((h i).2 h').2⟩⟩

/-- The flats of the arrangement of `D` over `K` are the nonempty `⋂_{i ∈ S} H_i`. -/
theorem goodReduction_mem_flats (h : ∀ i, (fun j => (D.α i j : K)) ≠ 0)
    (s : AffineSubspace K (Fin n → K)) :
    s ∈ (D.toArrangement K h).flats ↔ ∃ S : Finset ι,
      ((D.flatOver K S : AffineSubspace K (Fin n → K)) : Set (Fin n → K)).Nonempty ∧
        D.flatOver K S = s := by
  classical
  have hmeet : ∀ S : Finset ι,
      (D.toArrangement K h).meet (S.image (D.hyperplaneOver K)) = D.flatOver K S := by
    intro S
    change ⊤ ⊓ _ = _
    rw [top_inf_eq, Finset.inf_image]
    rfl
  have hhyp : ∀ H, H ∈ (D.toArrangement K h).hyperplanes ↔ ∃ i, D.hyperplaneOver K i = H := by
    intro H
    change H ∈ Finset.univ.image _ ↔ _
    simp
  simp only [Arrangement.flats, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨B, ⟨hB, hc⟩, rfl⟩
    have hBS : (Finset.univ.filter fun i => D.hyperplaneOver K i ∈ B).image
        (D.hyperplaneOver K) = B := by
      ext H
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, hiH⟩ => hiH ▸ hi, fun hH => ?_⟩
      obtain ⟨i, rfl⟩ := (hhyp H).1 (hB hH)
      exact ⟨i, hH, rfl⟩
    refine ⟨_, ?_, (hmeet _).symm.trans (congrArg _ hBS)⟩
    rwa [← hmeet, hBS]
  · rintro ⟨S, hne, rfl⟩
    refine ⟨S.image (D.hyperplaneOver K), ⟨?_, ?_⟩, hmeet S⟩
    · intro H hH
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hH
      exact (hhyp _).2 ⟨i, rfl⟩
    · rwa [Arrangement.IsCentralSubset, hmeet]

open scoped Classical in
/-- Every flat `t` is `⋂_{i ∈ I(t)} H_i`, where `I(t) = {i : t ⊆ H_i}`. -/
theorem goodReduction_flatOver_filter (h : ∀ i, (fun j => (D.α i j : K)) ≠ 0)
    (t : (D.toArrangement K h).L) :
    D.flatOver K (Finset.univ.filter fun i => OrderDual.ofDual t.1 ≤ D.hyperplaneOver K i) =
      OrderDual.ofDual t.1 := by
  obtain ⟨S, -, hS⟩ := (D.goodReduction_mem_flats K h _).1 t.2
  apply le_antisymm
  · conv_rhs => rw [← hS]
    exact Finset.inf_mono fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hS ▸ Finset.inf_le hi⟩
  · exact Finset.le_inf fun i hi => (Finset.mem_filter.1 hi).2

open scoped Classical in
/-- For flats `t, u` of the arrangement, the set of hyperplanes containing `t` is contained in the
set of hyperplanes containing `u` if and only if `t ≤ u` in `L(A)`. -/
theorem goodReduction_filter_subset_iff (h : ∀ i, (fun j => (D.α i j : K)) ≠ 0)
    (t u : (D.toArrangement K h).L) :
    (Finset.univ.filter fun i => OrderDual.ofDual t.1 ≤ D.hyperplaneOver K i) ≤
      (Finset.univ.filter fun i => OrderDual.ofDual u.1 ≤ D.hyperplaneOver K i) ↔ t ≤ u := by
  change _ ↔ OrderDual.ofDual u.1 ≤ OrderDual.ofDual t.1
  constructor
  · intro hsub
    calc OrderDual.ofDual u.1 = _ := (D.goodReduction_flatOver_filter K h u).symm
      _ ≤ _ := Finset.inf_mono hsub
      _ = OrderDual.ofDual t.1 := D.goodReduction_flatOver_filter K h t
  · intro hle i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hle.trans hi

open scoped Classical in
/-- The sets of hyperplanes containing some flat of the arrangement are exactly the sets `S` whose
intersection `⋂_{i ∈ S} H_i` is nonempty and contained in `H_i` only for `i ∈ S`. -/
theorem goodReduction_range_filter (h : ∀ i, (fun j => (D.α i j : K)) ≠ 0) :
    Set.range (fun t : (D.toArrangement K h).L =>
        Finset.univ.filter fun i => OrderDual.ofDual t.1 ≤ D.hyperplaneOver K i) =
      {S | ((D.flatOver K S : AffineSubspace K (Fin n → K)) : Set (Fin n → K)).Nonempty ∧
        ∀ i, (D.flatOver K S ≤ D.hyperplaneOver K i ↔ i ∈ S)} := by
  ext S
  constructor
  · rintro ⟨t, rfl⟩
    have ht := D.goodReduction_flatOver_filter K h t
    obtain ⟨T, hne, hT⟩ := (D.goodReduction_mem_flats K h _).1 t.2
    refine ⟨?_, fun i => ?_⟩
    · rwa [ht, ← hT]
    · rw [ht]
      simp
  · rintro ⟨hne, hS⟩
    refine ⟨⟨OrderDual.toDual (D.flatOver K S),
      (D.goodReduction_mem_flats K h _).2 ⟨S, hne, rfl⟩⟩, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hS i

/-- **Proposition 3.11.9** (p. 328): an arrangement defined over `ℤ` has good reduction for all
but finitely many primes `p`. For every field `K` of characteristic zero there is `N` such that
for every prime `p > N` and every field `F` of characteristic `p`, no normal `α_i` vanishes in
`F` and `L(A_K) ≅ L(A_F)`. -/
@[enumerative_combinatorics "prop_3_11_9"]
theorem eventually_hasGoodReduction [CharZero K] :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p → ∀ (F : Type u) [Field F] [CharP F p],
      ∃ hF : ∀ i, (fun j => (D.α i j : F)) ≠ 0, D.HasGoodReduction K F (D.cast_ne_zero K) hF := by
  classical
  choose Bc hBc using fun S : Finset ι =>
    goodReduction_exists_minor_bound (Matrix.of fun (i : S) j => D.α i j)
  choose Ba hBa using fun S : Finset ι =>
    goodReduction_exists_minor_bound
      (Matrix.of fun (i : S) => Sum.elim (D.α i) fun (_ : Unit) => D.a i)
  refine ⟨∑ S : Finset ι, (Bc S + Ba S) + ∑ i, ∑ j, (D.α i j).natAbs,
    fun p _ hNp F _ _ => ?_⟩
  have hS : ∀ S, Bc S + Ba S ≤ ∑ S : Finset ι, (Bc S + Ba S) := fun S =>
    Finset.single_le_sum (f := fun S => Bc S + Ba S) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ S)
  have hij : ∀ i j, (D.α i j).natAbs ≤ ∑ i, ∑ j, (D.α i j).natAbs := fun i j =>
    le_trans (Finset.single_le_sum (f := fun j => (D.α i j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun i => ∑ j, (D.α i j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i))
  have hF : ∀ i, (fun j => (D.α i j : F)) ≠ 0 := by
    intro i hi
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (D.α_ne i)
    exact goodReduction_intCast_ne_zero (R := F) hj (by have := hij i j; omega)
      (by simpa using congrFun hi j)
  refine ⟨hF, ?_⟩
  have hrc : ∀ S, (D.coeffMatrix K S).rank = (D.coeffMatrix F S).rank := fun S => by
    rw [coeffMatrix_eq_map, coeffMatrix_eq_map]
    exact goodReduction_rank_map_eq _ K F fun t f g => by
      have := hBc S t f g
      have := hS S
      omega
  have hra : ∀ S, (D.augMatrix K S).rank = (D.augMatrix F S).rank := fun S => by
    rw [augMatrix_eq_map, augMatrix_eq_map]
    exact goodReduction_rank_map_eq _ K F fun t f g => by
      have := hBa S t f g
      have := hS S
      omega
  let IK : (D.toArrangement K (D.cast_ne_zero K)).L ↪o Finset ι :=
    OrderEmbedding.ofMapLEIff _ (D.goodReduction_filter_subset_iff K _)
  let IF : (D.toArrangement F hF).L ↪o Finset ι :=
    OrderEmbedding.ofMapLEIff _ (D.goodReduction_filter_subset_iff F hF)
  have hr : Set.range IK = Set.range IF := by
    simp only [IK, IF, OrderEmbedding.coe_ofMapLEIff]
    rw [D.goodReduction_range_filter K, D.goodReduction_range_filter F]
    ext S
    simp only [Set.mem_ofPred_eq, goodReduction_closed_iff, hrc, hra]
  exact ⟨IK.orderIso.trans ((OrderIso.setCongr _ _ hr).trans IF.orderIso.symm)⟩

end IntArrangement

/-! ### The intersection poset and dimension (p. 329) -/

namespace Arrangement

section Dim

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (A : Arrangement K V)

omit [FiniteDimensional K V] in
/-- A subspace is a flat of `A` if and only if it is the intersection of a central set of
hyperplanes of `A`. -/
theorem mem_flats_iff {s : AffineSubspace K V} :
    s ∈ A.flats ↔ ∃ C ⊆ A.hyperplanes, A.IsCentralSubset C ∧ A.meet C = s := by
  classical
  simp only [flats, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset, and_assoc]

omit [FiniteDimensional K V] in
/-- The order of `L(A)` is reverse inclusion. -/
theorem L_le_iff {s t : A.L} : s ≤ t ↔ OrderDual.ofDual t.1 ≤ OrderDual.ofDual s.1 := Iff.rfl

omit [FiniteDimensional K V] in
/-- The strict order of `L(A)` is strict reverse inclusion. -/
theorem L_lt_iff {s t : A.L} : s < t ↔ OrderDual.ofDual t.1 < OrderDual.ofDual s.1 := Iff.rfl

omit [FiniteDimensional K V] in
/-- Every flat of `A` lies in the ambient flat. -/
theorem ofDual_le_ambient (t : A.L) : OrderDual.ofDual t.1 ≤ A.ambient := by
  obtain ⟨C, -, -, hC⟩ := A.mem_flats_iff.1 t.2
  rw [← hC]
  exact inf_le_left

omit [FiniteDimensional K V] in
/-- Every flat of `A` is nonempty. -/
theorem nonempty_ofDual (t : A.L) :
    ((OrderDual.ofDual t.1 : AffineSubspace K V) : Set V).Nonempty := by
  obtain ⟨C, -, hCc, hC⟩ := A.mem_flats_iff.1 t.2
  rw [← hC]
  exact hCc

omit [FiniteDimensional K V] in
/-- The ambient flat `0̂` is the least element of `L(A)`. -/
theorem bot_le_L (t : A.L) : A.bot ≤ t := A.ofDual_le_ambient t

/-- **Covers drop the dimension by one** (p. 329): if `t` covers `s` in `L(A)`, then
`dim t = dim s − 1`. -/
@[enumerative_combinatorics "lem_3_11_p329_covby_flat_dim"]
theorem flatDim_add_one_of_covBy {s t : A.L} (h : s ⋖ t) : A.flatDim t + 1 = A.flatDim s := by
  classical
  obtain ⟨C, hCA, -, hC⟩ := A.mem_flats_iff.1 t.2
  obtain ⟨C', hC'A, -, hC'⟩ := A.mem_flats_iff.1 s.2
  have hts : OrderDual.ofDual t.1 < OrderDual.ofDual s.1 := h.lt
  have hSamb := A.ofDual_le_ambient s
  obtain ⟨H, hHC, hSH⟩ : ∃ H ∈ C, ¬ OrderDual.ofDual s.1 ≤ H := by
    by_contra hcon
    push Not at hcon
    apply hts.not_ge
    rw [← hC]
    exact le_inf hSamb (Finset.le_inf fun H hH => hcon H hH)
  have hTH : OrderDual.ofDual t.1 ≤ H := by
    rw [← hC]
    exact inf_le_right.trans (Finset.inf_le (f := id) hHC)
  have hmeet : A.meet (insert H C') = OrderDual.ofDual s.1 ⊓ H := by
    rw [← hC']
    simp only [meet, Finset.inf_insert, id]
    rw [inf_left_comm, inf_comm H]
  have hTu : OrderDual.ofDual t.1 ≤ OrderDual.ofDual s.1 ⊓ H := le_inf hts.le hTH
  let u : A.L := ⟨OrderDual.toDual (OrderDual.ofDual s.1 ⊓ H), A.mem_flats_iff.2
    ⟨insert H C', Finset.insert_subset (hCA hHC) hC'A,
      by
        rw [IsCentralSubset, hmeet]
        obtain ⟨p, hp⟩ := A.nonempty_ofDual t
        exact ⟨p, hTu hp⟩, hmeet⟩⟩
  have hsu : s < u := by
    rw [L_lt_iff]
    exact lt_of_le_of_ne inf_le_left fun e => hSH (e ▸ inf_le_right)
  have hut : u ≤ t := hTu
  have hut' : u = t := hut.eq_of_not_lt (h.2 hsu)
  have hut'' : OrderDual.ofDual s.1 ⊓ H = OrderDual.ofDual t.1 := congrArg (fun w : A.L => w.1) hut'
  have := finrank_direction_inf_add_one hSamb (A.le_ambient H (hCA hHC))
    (A.finrank_hyp H (hCA hHC)) hSH (hut'' ▸ A.nonempty_ofDual t)
  rwa [hut''] at this

/-- The dimension of a flat is at most the dimension of the arrangement. -/
theorem flatDim_le_dim (t : A.L) : A.flatDim t ≤ A.dim :=
  Submodule.finrank_mono (AffineSubspace.direction_le (A.ofDual_le_ambient t))

/-- The dimension of flats is strictly antitone on `L(A)`. -/
theorem flatDim_lt_flatDim_of_lt {s t : A.L} (h : s < t) : A.flatDim t < A.flatDim s :=
  Submodule.finrank_lt_finrank_of_lt
    (AffineSubspace.direction_lt_of_nonempty ((A.L_lt_iff).1 h) (A.nonempty_ofDual t))

/-- **Dimension from the poset** (p. 329): every flat `t` of `L(A)` has height `n − dim t`
(`n = dim(A)`): the longest chains `0̂ = t_0 < ⋯ < t_k = t` have length `k = n − dim t`. -/
@[enumerative_combinatorics "lem_3_11_p329_dim_eq_rank"]
theorem height_add_flatDim (t : A.L) : Order.height t + A.flatDim t = A.dim := by
  suffices h : ∀ t : A.L, Order.height t = ((A.dim - A.flatDim t : ℕ) : ℕ∞) by
    rw [h, ← Nat.cast_add, Nat.sub_add_cancel (A.flatDim_le_dim t)]
  intro t
  induction t using WellFoundedLT.induction with
  | _ t ih =>
  apply le_antisymm
  · rw [Order.height_le_coe_iff]
    intro y hy
    rw [ih y hy, Nat.cast_lt]
    have := A.flatDim_lt_flatDim_of_lt hy
    have := A.flatDim_le_dim y
    omega
  · rcases (A.bot_le_L t).lt_or_eq with hb | hb
    · obtain ⟨y, -, hy⟩ := exists_le_covBy_of_lt hb
      have h1 := A.flatDim_add_one_of_covBy hy
      have h2 := Order.height_add_one_le hy.lt
      rw [ih y hy.lt] at h2
      have h3 := A.flatDim_le_dim y
      calc ((A.dim - A.flatDim t : ℕ) : ℕ∞) = ((A.dim - A.flatDim y : ℕ) : ℕ∞) + 1 := by
            norm_cast; omega
        _ ≤ _ := h2
    · subst hb
      change ((A.dim - A.dim : ℕ) : ℕ∞) ≤ _
      simp

/-- **Order isomorphisms preserve dimension** (p. 329): if `A` and `B` have the same dimension
and `e : L(A) ≅ L(B)`, then `dim (e t) = dim t` for every `t ∈ L(A)`. -/
@[enumerative_combinatorics "lem_3_11_p329_flat_dim_iso"]
theorem flatDim_orderIso {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (B : Arrangement F W) (hd : A.dim = B.dim) (e : A.L ≃o B.L)
    (t : A.L) : B.flatDim (e t) = A.flatDim t := by
  have h1 := A.height_add_flatDim t
  have h2 := B.height_add_flatDim (e t)
  rw [Order.height_orderIso, ← hd] at h2
  have hne : Order.height t ≠ ⊤ := by
    intro h
    rw [h] at h1
    simp at h1
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
  rw [← hk] at h1 h2
  norm_cast at h1 h2
  omega

/-- **Characteristic polynomials of isomorphic intersection posets** (p. 330): if `A` and `B`
have the same dimension and `L(A) ≅ L(B)`, then `χ_A = χ_B`. -/
@[enumerative_combinatorics "lem_3_11_p330_char_poly_eq_of_iso"]
theorem charPoly_eq_of_orderIso {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (B : Arrangement F W) (hd : A.dim = B.dim) (e : A.L ≃o B.L) :
    A.charPoly = B.charPoly := by
  have hbot : e A.bot = B.bot :=
    le_antisymm (e.le_symm_apply.1 (A.bot_le_L _)) (B.bot_le_L _)
  unfold charPoly
  refine Fintype.sum_equiv e.toEquiv _ _ fun t => ?_
  change _ = C (IncidenceAlgebra.mu ℤ B.bot (e t)) * X ^ B.flatDim (e t)
  rw [← hbot, mu_orderIso_apply, A.flatDim_orderIso B hd e]

end Dim

open scoped Classical in
/-- **Möbius inversion on `L(A)`** (p. 330): if `f(t) = ∑_{u ≥ t} g(u)` for all `t ∈ L(A)`, then
`g(t) = ∑_{u ≥ t} μ(t, u) f(u)` for all `t`. -/
@[enumerative_combinatorics "lem_3_11_p330_mobius_inversion_flats"]
theorem mobius_inversion_flats {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : Arrangement K V) (f g : A.L → ℤ) (h : ∀ t, f t = ∑ u with t ≤ u, g u) (t : A.L) :
    g t = ∑ u with t ≤ u, IncidenceAlgebra.mu ℤ t u * f u := by
  let : LocallyFiniteOrderTop A.L :=
    LocallyFiniteOrderTop.ofIci A.L (fun a => Finset.univ.filter (a ≤ ·)) (by simp)
  have hIci : ∀ t : A.L, Finset.Ici t = Finset.univ.filter (t ≤ ·) := fun t => by
    ext; simp
  have := (moebius_inversion_Ici_iff (𝕜 := ℤ) g f).1 (fun s => by rw [h s, hIci]) t
  rw [this, hIci]

end Arrangement

/-- **Points of a flat over a finite field** (p. 329): over a finite field with `q` elements, a
nonempty flat `t` has `#t = q^{dim t}` points. -/
@[enumerative_combinatorics "lem_3_11_p329_card_flat"]
theorem card_affineSubspace {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (s : AffineSubspace F V) (hs : (s : Set V).Nonempty) :
    Nat.card s = Nat.card F ^ finrank F s.direction := by
  obtain ⟨p, hp⟩ := hs
  have : Nonempty s := ⟨⟨p, hp⟩⟩
  rw [← Nat.card_congr (Equiv.vaddConst (⟨p, hp⟩ : s)), Module.natCard_eq_pow_finrank (K := F)]

namespace Arrangement

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (B : Arrangement F V)

/-- Membership in a finite intersection of affine subspaces. -/
theorem mem_finset_inf_id_iff (S : Finset (AffineSubspace F V)) (x : V) :
    x ∈ S.inf id ↔ ∀ H ∈ S, x ∈ H := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert H S _ ih => simp [Finset.inf_insert, AffineSubspace.mem_inf_iff, ih]

/-- For a point `x` of the ambient flat, the flat `u_x` cut out by the hyperplanes through `x`:
`x` lies on a flat `t` if and only if `t ≤ u_x`, and `u_x = 0̂` if and only if `x` lies on no
hyperplane. -/
theorem exists_forall_mem_iff_le {x : V} (hx : x ∈ B.ambient) :
    ∃ u : B.L, (∀ t : B.L, x ∈ OrderDual.ofDual t.1 ↔ t ≤ u) ∧
      (u = B.bot ↔ ∀ H ∈ B.hyperplanes, x ∉ H) := by
  classical
  set Bx := B.hyperplanes.filter (x ∈ ·) with hBx
  have hxm : x ∈ B.meet Bx :=
    (AffineSubspace.mem_inf_iff _ _ _).2
      ⟨hx, (mem_finset_inf_id_iff _ _).2 fun H hH => (Finset.mem_filter.1 hH).2⟩
  let u : B.L := ⟨OrderDual.toDual (B.meet Bx),
    B.mem_flats_iff.2 ⟨Bx, Finset.filter_subset _ _, ⟨x, hxm⟩, rfl⟩⟩
  refine ⟨u, fun t => ⟨fun hxt => ?_, fun htu => htu hxm⟩, ⟨fun hu H hH hxH => ?_, fun h => ?_⟩⟩
  · obtain ⟨C, hCA, -, hC⟩ := B.mem_flats_iff.1 t.2
    rw [L_le_iff]
    change B.meet Bx ≤ OrderDual.ofDual t.1
    rw [← hC] at hxt ⊢
    have hxC := (mem_finset_inf_id_iff _ _).1 ((AffineSubspace.mem_inf_iff _ _ _).1 hxt).2
    refine inf_le_inf_left _ (Finset.inf_mono fun H hH => ?_)
    exact Finset.mem_filter.2 ⟨hCA hH, hxC H hH⟩
  · have hmeet : B.meet Bx = B.ambient := congrArg (fun w : B.L => OrderDual.ofDual w.1) hu
    have hle : B.ambient ≤ H := by
      rw [← hmeet]
      exact inf_le_right.trans (Finset.inf_le (f := id) (Finset.mem_filter.2 ⟨hH, hxH⟩))
    have hHeq : H = B.ambient := le_antisymm (B.le_ambient H hH) hle
    have := B.finrank_hyp H hH
    rw [hHeq] at this
    omega
  · have hBx0 : Bx = ∅ := Finset.filter_eq_empty_iff.2 fun H hH => h H hH
    apply Subtype.ext
    change OrderDual.toDual (B.meet Bx) = OrderDual.toDual B.ambient
    rw [hBx0]
    simp [meet]

end Arrangement

/-- **The finite field method for an arrangement over a finite field** (p. 330): for an
arrangement `B` over a field with `q` elements, `χ_B(q)` is the number of points of the ambient
flat lying on no hyperplane of `B`. -/
@[enumerative_combinatorics "lem_3_11_p330_char_poly_eval_card"]
theorem Arrangement.charPoly_eval_card {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (B : Arrangement F V) :
    B.charPoly.eval (Nat.card F : ℤ) =
      (((B.ambient : Set V) \ ⋃ H ∈ B.hyperplanes, (H : Set V)).ncard : ℤ) := by
  classical
  have : Finite V := Module.finite_of_finite F
  have : Fintype V := Fintype.ofFinite V
  have hL : B.charPoly.eval (Nat.card F : ℤ) =
      ∑ x : V, ∑ t : B.L,
        if x ∈ OrderDual.ofDual t.1 then IncidenceAlgebra.mu ℤ B.bot t else 0 := by
    rw [Finset.sum_comm]
    simp only [Arrangement.charPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hc := card_affineSubspace (OrderDual.ofDual t.1) (B.nonempty_ofDual t)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    rw [hc]
    push_cast
    rfl
  have hR : (((B.ambient : Set V) \ ⋃ H ∈ B.hyperplanes, (H : Set V)).ncard : ℤ) =
      ∑ x : V, if x ∈ B.ambient ∧ ∀ H ∈ B.hyperplanes, x ∉ H then 1 else 0 := by
    have hset : ((B.ambient : Set V) \ ⋃ H ∈ B.hyperplanes, (H : Set V)) =
        ↑(Finset.univ.filter fun x : V => x ∈ B.ambient ∧ ∀ H ∈ B.hyperplanes, x ∉ H) := by
      ext x
      simp
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
    push_cast
    rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ B.ambient
  · obtain ⟨u, hu, hbot⟩ := B.exists_forall_mem_iff_le hx
    simp only [hu, hx, true_and, ← hbot]
    rw [← Finset.sum_filter]
    have hfil : Finset.univ.filter (· ≤ u) = Finset.Icc B.bot u := by
      ext w
      simp [B.bot_le_L w]
    rw [hfil, IncidenceAlgebra.sum_Icc_mu_right]
    simp only [eq_comm]
  · have hx' : ∀ t : B.L, x ∉ OrderDual.ofDual t.1 := fun t hxt => hx (B.ofDual_le_ambient t hxt)
    simp [hx, hx']

/-! ### The finite field method (pp. 329-330) -/

namespace IntArrangement

variable {n : ℕ} {ι : Type*} [Fintype ι] (D : IntArrangement n ι) (K : Type*) [Field K]

/-- **Theorem 3.11.10** (p. 329): let `A` be an arrangement defined over `ℤ`, viewed over a field
`K` of characteristic zero, with good reduction `L(A) ≅ L(A_q)` over a finite field `F` with `q`
elements. Then `χ_A(q) = #(F^n − ⋃_{H ∈ A_q} H)`. -/
@[enumerative_combinatorics "thm_3_11_10"]
theorem charPoly_eval_card_eq [CharZero K] (F : Type*) [Field F] [Finite F]
    (hF : ∀ i, (fun j => (D.α i j : F)) ≠ 0) (hD : D.HasGoodReduction K F (D.cast_ne_zero K) hF) :
    (D.toArrangementOfCharZero K).charPoly.eval (Nat.card F : ℤ) =
      ((Set.univ \ ⋃ H ∈ (D.toArrangement F hF).hyperplanes,
        (H : Set (Fin n → F))).ncard : ℤ) := by
  obtain ⟨e⟩ := hD
  have hdK : (D.toArrangementOfCharZero K).dim = n := by
    change finrank K (⊤ : AffineSubspace K (Fin n → K)).direction = n
    rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]
  have hdF : (D.toArrangement F hF).dim = n := by
    change finrank F (⊤ : AffineSubspace F (Fin n → F)).direction = n
    rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]
  rw [Arrangement.charPoly_eq_of_orderIso _ (D.toArrangement F hF) (hdK.trans hdF.symm) e,
    Arrangement.charPoly_eval_card]
  rfl

/-- **Theorem 3.11.10, second form** (p. 329): under the hypotheses of Theorem 3.11.10,
`χ_A(q) = q^n − #⋃_{H ∈ A_q} H`. -/
@[enumerative_combinatorics "lem_3_11_p329_char_poly_eval_sub"]
theorem charPoly_eval_card_eq_sub [CharZero K] (F : Type*) [Field F] [Finite F]
    (hF : ∀ i, (fun j => (D.α i j : F)) ≠ 0) (hD : D.HasGoodReduction K F (D.cast_ne_zero K) hF) :
    (D.toArrangementOfCharZero K).charPoly.eval (Nat.card F : ℤ) =
      (Nat.card F : ℤ) ^ n -
        ((⋃ H ∈ (D.toArrangement F hF).hyperplanes, (H : Set (Fin n → F))).ncard : ℤ) := by
  rw [charPoly_eval_card_eq D K F hF hD, Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _),
    Nat.cast_sub (Set.ncard_le_ncard (Set.subset_univ _)), Set.ncard_univ, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]
  push_cast
  rfl

end IntArrangement

end EnumerativeCombinatorics
