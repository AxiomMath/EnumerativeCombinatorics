/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.NoncommutativeSeries.Recognizable

/-!
# The Hadamard product of a rational and an algebraic series (Proposition 6.6.12)

Section 6.6 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 207-208:

* the matrix system `𝒮` of a proper algebraic system `zᵢ = pᵢ` and a monoid homomorphism
  `μ : X* → K^{m × m}`, obtained from `pᵢ` by replacing each letter `z_t` with the matrix
  `M_t = (z_t^{jk})` of new unknowns and each letter `x ∈ X` with the matrix `μ(x)x`; it is proper,
  and its solution has the components `s_i^{jk} = ∑_w μ(w)_{jk} ⟨tᵢ, w⟩ w` (p. 208);
* Proposition 6.6.12: the Hadamard product `S ⊙ T` of a rational series `S` and an algebraic series
  `T` is algebraic.

The Hadamard product `NCPowerSeries.hadamard` is defined in
`EnumerativeCombinatorics.Definitions`.

## Implementation notes

The solution of the matrix system is `Ψ(tᵢ)_{jk}`, where `Ψ : K⟨⟨X⟩⟩ → K⟨⟨X⟩⟩^{m × m}`,
`⟨Ψ(U)_{jk}, w⟩ = μ(w)_{jk} ⟨U, w⟩`, is a `K`-algebra homomorphism
(`NCPowerSeries.weightMatrixAlgHom`). Properness of the matrix system comes from the grading of
`K⟨X ∪ Z'⟩` by word length. For Proposition 6.6.12 we use the `λ μ γ` form of recognizability
and the closure of algebraic series under taking a `K`-linear combination of the components of
the solution of one proper system (`isAlgebraicNC_of_sub_eq_sum_smul`), which adds one unknown.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open NCPowerSeries

noncomputable section

/-! ### Coefficients of series -/

namespace NCPowerSeries

variable {X K : Type*} [CommRing K]

/-- The constant coefficient of a series is its coefficient at the empty word. -/
theorem constantCoeff_eq_coeff_one (S : NCPowerSeries X K) : constantCoeff S = coeff 1 S := rfl

open Classical in
/-- The coefficient of the constant series `c` at `w` is `c` if `w = 1` and `0` otherwise. -/
theorem coeff_algebraMap (c : K) (w : FreeMonoid X) :
    coeff w (algebraMap K (NCPowerSeries X K) c) = if w = 1 then c else 0 := by
  change coeff w (c • (1 : NCPowerSeries X K)) = _
  rw [coeff_smul, coeff_one]
  split_ifs <;> simp

/-- The constant coefficient of `c • S` is `c` times the constant coefficient of `S`. -/
theorem constantCoeff_smul (c : K) (S : NCPowerSeries X K) :
    constantCoeff (c • S) = c * constantCoeff S := rfl

open Classical in
/-- The coefficient of the letter series `x` at `w` is `1` if `w = x` and `0` otherwise. -/
theorem coeff_ofLetter (x : X) (w : FreeMonoid X) :
    coeff w (ofLetter x : NCPowerSeries X K) = if w = FreeMonoid.of x then 1 else 0 := rfl

/-! ### The matrix weighting `Ψ` -/

variable {m : ℕ}

/-- The matrix weighting `Ψ(U)` of a series by a monoid homomorphism `μ : X* → K^{m × m}`: the
matrix of series with `⟨Ψ(U)_{jk}, w⟩ = μ(w)_{jk} ⟨U, w⟩`. -/
def weightMatrix (μ : FreeMonoid X →* Matrix (Fin m) (Fin m) K) (U : NCPowerSeries X K) :
    Matrix (Fin m) (Fin m) (NCPowerSeries X K) :=
  Matrix.of fun j k => (fun w => μ w j k * coeff w U : NCPowerSeries X K)

/-- `⟨Ψ(U)_{jk}, w⟩ = μ(w)_{jk} ⟨U, w⟩`. -/
theorem coeff_weightMatrix (μ : FreeMonoid X →* Matrix (Fin m) (Fin m) K)
    (U : NCPowerSeries X K) (j k : Fin m) (w : FreeMonoid X) :
    coeff w (weightMatrix μ U j k) = μ w j k * coeff w U := rfl

/-- The matrix weighting of a letter `x` is `μ(x)x`, with `(j, k)` entry `μ(x)_{jk} x`. -/
theorem weightMatrix_ofLetter (μ : FreeMonoid X →* Matrix (Fin m) (Fin m) K) (x : X)
    (j k : Fin m) :
    weightMatrix μ (ofLetter x) j k = μ (FreeMonoid.of x) j k • ofLetter x := by
  classical
  ext w
  rw [coeff_weightMatrix, coeff_smul, coeff_ofLetter]
  split_ifs with h
  · rw [h]
  · simp

/-- The matrix weighting `Ψ : K⟨⟨X⟩⟩ → K⟨⟨X⟩⟩^{m × m}` as a `K`-algebra homomorphism. -/
def weightMatrixAlgHom (μ : FreeMonoid X →* Matrix (Fin m) (Fin m) K) :
    NCPowerSeries X K →ₐ[K] Matrix (Fin m) (Fin m) (NCPowerSeries X K) where
  toFun := weightMatrix μ
  map_one' := by
    classical
    ext j k w
    rw [coeff_weightMatrix, coeff_one, Matrix.one_apply]
    by_cases hjk : j = k <;> by_cases hw : w = 1 <;> simp [hjk, hw, coeff_one, coeff_zero]
  map_mul' U V := by
    ext j k w
    rw [coeff_weightMatrix, Matrix.mul_apply, coeff_sum, coeff_mul, Finset.mul_sum]
    simp_rw [coeff_mul, coeff_weightMatrix]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← mem_splits.mp hq, map_mul, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  map_zero' := by
    ext j k w
    simp [coeff_weightMatrix, coeff_zero]
  map_add' U V := by
    ext j k w
    simp [coeff_weightMatrix, coeff_add, mul_add]
  commutes' c := by
    classical
    ext j k w
    rw [coeff_weightMatrix, coeff_algebraMap, Matrix.algebraMap_matrix_apply]
    by_cases hjk : j = k <;> by_cases hw : w = 1 <;> simp [hjk, hw, coeff_algebraMap, coeff_zero]

/-- The algebra homomorphism `weightMatrixAlgHom μ` sends `U` to `weightMatrix μ U`. -/
theorem weightMatrixAlgHom_apply (μ : FreeMonoid X →* Matrix (Fin m) (Fin m) K)
    (U : NCPowerSeries X K) : weightMatrixAlgHom μ U = weightMatrix μ U := rfl

end NCPowerSeries

/-! ### Homogeneity in word length -/

section Homogeneous

variable {K Y : Type*} [CommRing K]

/-- A polynomial `f ∈ K⟨Y⟩` is homogeneous of degree `r` if its coefficient vanishes at every
word whose length is not `r`. -/
def IsWordHomogeneous (r : ℕ) (f : MonoidAlgebra K (FreeMonoid Y)) : Prop :=
  ∀ v : FreeMonoid Y, v.length ≠ r → f.coeff v = 0

/-- The zero polynomial is homogeneous of every degree. -/
theorem isWordHomogeneous_zero (r : ℕ) :
    IsWordHomogeneous r (0 : MonoidAlgebra K (FreeMonoid Y)) :=
  fun _ _ => rfl

/-- A monomial `c w` is homogeneous of degree `|w|`. -/
theorem isWordHomogeneous_single (w : FreeMonoid Y) (c : K) :
    IsWordHomogeneous w.length (MonoidAlgebra.single w c) := by
  classical
  intro v hv
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
  rintro rfl
  exact hv rfl

/-- A monomial `c y` on a single letter `y` is homogeneous of degree `1`. -/
theorem isWordHomogeneous_single_of (y : Y) (c : K) :
    IsWordHomogeneous 1 (MonoidAlgebra.single (FreeMonoid.of y) c) :=
  FreeMonoid.length_of y ▸ isWordHomogeneous_single _ c

/-- A finite sum of polynomials homogeneous of degree `r` is homogeneous of degree `r`. -/
theorem IsWordHomogeneous.sum {α : Type*} {r : ℕ} {s : Finset α}
    {f : α → MonoidAlgebra K (FreeMonoid Y)} (hf : ∀ a ∈ s, IsWordHomogeneous r (f a)) :
    IsWordHomogeneous r (∑ a ∈ s, f a) := by
  intro v hv
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun a ha => hf a ha v hv

/-- The product of polynomials homogeneous of degrees `r` and `s` is homogeneous of degree
`r + s`. -/
theorem IsWordHomogeneous.mul {r s : ℕ} {f g : MonoidAlgebra K (FreeMonoid Y)}
    (hf : IsWordHomogeneous r f) (hg : IsWordHomogeneous s g) :
    IsWordHomogeneous (r + s) (f * g) := by
  classical
  intro v hv
  rw [MonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => if_neg ?_
  rintro rfl
  exact hv (by rw [FreeMonoid.length_mul, not_imp_comm.mp (hf a) (Finsupp.mem_support_iff.mp ha),
    not_imp_comm.mp (hg b) (Finsupp.mem_support_iff.mp hb)])

end Homogeneous

section MatrixSystem

variable {X K ι : Type*} [CommRing K] {m : ℕ}

/-- The matrices substituted for the letters of `X ∪ Z` in the matrix system of p. 208: a letter
`x ∈ X` goes to `μ(x)x`, the matrix with `(j, k)` entry `μ(x)_{jk} x`, and a letter `z_t` goes to
the matrix `M_t` of the new unknowns, `(M_t)_{jk} = z_t^{jk}`. The new unknowns `z_t^{jk}` are
indexed by `ι × Fin m × Fin m`. -/
@[enumerative_combinatorics "def_6_6_p208_matrix_system"]
def matrixSystemLetter (μ : FreeMonoid X →* Matrix (Fin m) (Fin m) K) :
    FreeMonoid (X ⊕ ι) →*
      Matrix (Fin m) (Fin m) (MonoidAlgebra K (FreeMonoid (X ⊕ (ι × Fin m × Fin m)))) :=
  FreeMonoid.lift <| Sum.elim
    (fun x => Matrix.of fun j k =>
      MonoidAlgebra.single (FreeMonoid.of (Sum.inl x)) (μ (FreeMonoid.of x) j k))
    (fun t => Matrix.of fun j k => MonoidAlgebra.single (FreeMonoid.of (Sum.inr (t, j, k))) 1)

/-- The matrix system `𝒮 : z_i^{jk} = p_i^{jk}` of a system `zᵢ = pᵢ` and a monoid homomorphism
`μ : X* → K^{m × m}` (p. 208): `p_i^{jk} ∈ K⟨X ∪ Z'⟩` is the `(j, k)` entry of the matrix obtained
from `pᵢ` by replacing each letter `z_t` with `M_t = (z_t^{jk})` and each letter `x ∈ X` with
`μ(x)x`, and performing the matrix additions and multiplications. -/
@[enumerative_combinatorics "def_6_6_p208_matrix_system"]
def matrixSystem (μ : FreeMonoid X →* Matrix (Fin m) (Fin m) K)
    (p : ι → MonoidAlgebra K (FreeMonoid (X ⊕ ι))) :
    ι × Fin m × Fin m → MonoidAlgebra K (FreeMonoid (X ⊕ (ι × Fin m × Fin m))) :=
  fun a => MonoidAlgebra.lift K _ (FreeMonoid (X ⊕ ι)) (matrixSystemLetter μ) (p a.1) a.2.1 a.2.2

/-- The `(j, k)` entry of the matrix substituted for a letter `x ∈ X` is `μ(x)_{jk} x`. -/
theorem matrixSystemLetter_of_inl (μ : FreeMonoid X →* Matrix (Fin m) (Fin m) K) (x : X)
    (j k : Fin m) :
    matrixSystemLetter (ι := ι) μ (FreeMonoid.of (Sum.inl x)) j k =
      MonoidAlgebra.single (FreeMonoid.of (Sum.inl x)) (μ (FreeMonoid.of x) j k) := by
  simp [matrixSystemLetter]

/-- The `(j, k)` entry of the matrix substituted for a letter `z_t` is `z_t^{jk}`. -/
theorem matrixSystemLetter_of_inr (μ : FreeMonoid X →* Matrix (Fin m) (Fin m) K) (t : ι)
    (j k : Fin m) :
    matrixSystemLetter μ (FreeMonoid.of (Sum.inr t)) j k =
      MonoidAlgebra.single (FreeMonoid.of (Sum.inr (t, j, k))) 1 := by
  simp [matrixSystemLetter]

/-- Every entry of the matrix substituted for a word `w ∈ (X ∪ Z)*` is homogeneous of degree
`|w|`. -/
theorem isWordHomogeneous_matrixSystemLetter (μ : FreeMonoid X →* Matrix (Fin m) (Fin m) K)
    (w : FreeMonoid (X ⊕ ι)) (j k : Fin m) :
    IsWordHomogeneous w.length (matrixSystemLetter μ w j k) := by
  induction w using FreeMonoid.inductionOn' generalizing j k with
  | one =>
    rw [map_one, Matrix.one_apply]
    split_ifs
    · rw [MonoidAlgebra.one_def]
      exact isWordHomogeneous_single 1 1
    · exact isWordHomogeneous_zero _
  | of_mul y w ih =>
    rw [map_mul, Matrix.mul_apply, FreeMonoid.length_mul, FreeMonoid.length_of]
    refine IsWordHomogeneous.sum fun l _ => IsWordHomogeneous.mul ?_ (ih l k)
    cases y with
    | inl x =>
      rw [matrixSystemLetter_of_inl]
      exact isWordHomogeneous_single_of _ _
    | inr t =>
      rw [matrixSystemLetter_of_inr]
      exact isWordHomogeneous_single_of _ _

/-- The coefficient at `v` of the `(j, k)` entry of the matrix obtained from `P ∈ K⟨X ∪ Z⟩` is
`∑_w ⟨P, w⟩ ⟨M(w)_{jk}, v⟩`, where `M(w)` is the matrix substituted for the word `w`. -/
theorem coeff_lift_matrixSystemLetter_apply (μ : FreeMonoid X →* Matrix (Fin m) (Fin m) K)
    (P : MonoidAlgebra K (FreeMonoid (X ⊕ ι))) (j k : Fin m)
    (v : FreeMonoid (X ⊕ (ι × Fin m × Fin m))) :
    (MonoidAlgebra.lift K _ (FreeMonoid (X ⊕ ι)) (matrixSystemLetter μ) P j k).coeff v =
      ∑ w ∈ P.coeff.support, P.coeff w * (matrixSystemLetter μ w j k).coeff v := by
  rw [MonoidAlgebra.lift_apply, Finsupp.sum, Matrix.sum_apply, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp [Matrix.smul_apply, MonoidAlgebra.coeff_smul]

/-- The matrix system of a proper algebraic system is proper. -/
theorem IsProperAlgebraicSystem.matrixSystem (μ : FreeMonoid X →* Matrix (Fin m) (Fin m) K)
    {p : ι → MonoidAlgebra K (FreeMonoid (X ⊕ ι))} (hp : IsProperAlgebraicSystem p) :
    IsProperAlgebraicSystem (matrixSystem μ p) := by
  classical
  rintro ⟨i, j, k⟩
  have h := hp i
  refine ⟨?_, fun b => ?_⟩ <;>
    rw [EnumerativeCombinatorics.matrixSystem, coeff_lift_matrixSystemLetter_apply] <;>
    refine Finset.sum_eq_zero fun w _ => ?_
  · by_cases hw : w = 1
    · rw [hw, h.1, zero_mul]
    · rw [isWordHomogeneous_matrixSystemLetter μ w j k 1 (by simpa [eq_comm] using hw), mul_zero]
  · by_cases hw : w.length = 1
    · obtain ⟨y, rfl⟩ := FreeMonoid.length_eq_one.mp hw
      cases y with
      | inl x =>
        rw [matrixSystemLetter_of_inl, MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg,
          mul_zero]
        exact fun e => Sum.inl_ne_inr (FreeMonoid.of_injective e)
      | inr t => rw [h.2 t, zero_mul]
    · rw [isWordHomogeneous_matrixSystemLetter μ w j k _ (by simpa [eq_comm] using hw),
        mul_zero]

/-- Substituting `s_t^{jk} = Ψ(t_t)_{jk}` into the matrix of a polynomial `P ∈ K⟨X ∪ Z⟩` gives
`Ψ` of the substitution `z_t ↦ t_t` into `P`. -/
theorem mapMatrix_substNC_comp_lift_matrixSystemLetter
    (μ : FreeMonoid X →* Matrix (Fin m) (Fin m) K) (t : ι → NCPowerSeries X K) :
    (substNC (fun a : ι × Fin m × Fin m => weightMatrix μ (t a.1) a.2.1 a.2.2)).mapMatrix.comp
        (MonoidAlgebra.lift K _ (FreeMonoid (X ⊕ ι)) (matrixSystemLetter μ)) =
      (weightMatrixAlgHom μ).comp (substNC t) := by
  apply MonoidAlgebra.algHom_ext'
  · apply FreeMonoid.hom_eq
    rintro (x | i)
    · ext j k : 2
      simp [substNC, matrixSystemLetter_of_inl, weightMatrixAlgHom_apply, weightMatrix_ofLetter]
    · ext j k : 2
      simp [substNC, matrixSystemLetter_of_inr, weightMatrixAlgHom_apply]
  · exact Subsingleton.elim _ _

/-- If `zᵢ = pᵢ` is a proper algebraic system with solution `(tᵢ)` and `μ : X* → K^{m × m}` is a
monoid homomorphism, then the matrix system `𝒮 : z_i^{jk} = p_i^{jk}` is proper, and its solution
is `s_i^{jk} = ∑_w μ(w)_{jk} ⟨tᵢ, w⟩ w`, i.e. `⟨s_i^{jk}, w⟩ = μ(w)_{jk} ⟨tᵢ, w⟩` for all
`w ∈ X*` (proof of Proposition 6.6.12, p. 208). -/
@[enumerative_combinatorics "lem_6_6_p208_matrix_system"]
theorem isProperAlgebraicSystem_matrixSystem_and_isAlgSystemSolution
    (μ : FreeMonoid X →* Matrix (Fin m) (Fin m) K)
    {p : ι → MonoidAlgebra K (FreeMonoid (X ⊕ ι))} {t : ι → NCPowerSeries X K}
    (hp : IsProperAlgebraicSystem p) (ht : IsAlgSystemSolution p t) :
    IsProperAlgebraicSystem (matrixSystem μ p) ∧
      IsAlgSystemSolution (matrixSystem μ p)
        (fun a => (fun w => μ w a.2.1 a.2.2 * coeff w (t a.1) : NCPowerSeries X K)) := by
  refine ⟨hp.matrixSystem μ, fun a => ⟨?_, ?_⟩⟩
  · change μ 1 a.2.1 a.2.2 * coeff 1 (t a.1) = 0
    rw [← constantCoeff_eq_coeff_one, (ht a.1).1, mul_zero]
  · obtain ⟨i, j, k⟩ := a
    have h := congrArg (fun M => M j k)
      (DFunLike.congr_fun (mapMatrix_substNC_comp_lift_matrixSystemLetter μ t) (p i))
    simp only [AlgHom.comp_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
      weightMatrixAlgHom_apply, ← (ht i).2] at h
    exact h.symm

end MatrixSystem

/-! ### Renaming unknowns and linear combinations of components -/

section Closure

variable {X K : Type*} [CommRing K]

/-- Renaming the unknowns of a polynomial in `K⟨X ∪ Z⟩` along a map `f : ι₁ → ι₂`:
`x ↦ x`, `z_b ↦ z_{f(b)}`. -/
def renameUnknowns {ι₁ ι₂ : Type*} (f : ι₁ → ι₂) :
    MonoidAlgebra K (FreeMonoid (X ⊕ ι₁)) →ₐ[K] MonoidAlgebra K (FreeMonoid (X ⊕ ι₂)) :=
  MonoidAlgebra.mapDomainAlgHom K K (FreeMonoid.map (Sum.map id f))

/-- Substituting `R` into the renaming of `P` along `f` is substituting `R ∘ f` into `P`. -/
theorem substNC_renameUnknowns {ι₁ ι₂ : Type*} (f : ι₁ → ι₂) (R : ι₂ → NCPowerSeries X K)
    (P : MonoidAlgebra K (FreeMonoid (X ⊕ ι₁))) :
    substNC R (renameUnknowns f P) = substNC (R ∘ f) P := by
  have : (substNC R).comp (renameUnknowns f) = substNC (R ∘ f) := by
    apply MonoidAlgebra.algHom_ext'
    · apply FreeMonoid.hom_eq
      rintro (x | i) <;> simp [substNC, renameUnknowns]
    · exact Subsingleton.elim _ _
  exact DFunLike.congr_fun this P

/-- The monoid homomorphism `FreeMonoid.map g` is injective when `g` is. -/
theorem freeMonoid_map_injective {α β : Type*} {g : α → β}
    (hg : Function.Injective g) : Function.Injective (FreeMonoid.map g) := by
  intro u v h
  have := congrArg FreeMonoid.toList h
  rw [FreeMonoid.toList_map, FreeMonoid.toList_map] at this
  exact FreeMonoid.toList.injective (List.map_injective_iff.mpr hg this)

/-- Renaming the unknowns along an injective map `f`, the coefficient of the renamed word `w` is
the coefficient of `w`. -/
theorem coeff_renameUnknowns_map {ι₁ ι₂ : Type*} {f : ι₁ → ι₂} (hf : Function.Injective f)
    (P : MonoidAlgebra K (FreeMonoid (X ⊕ ι₁))) (w : FreeMonoid (X ⊕ ι₁)) :
    (renameUnknowns f P).coeff (FreeMonoid.map (Sum.map id f) w) = P.coeff w := by
  rw [renameUnknowns, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.coeff_mapDomain,
    Finsupp.mapDomain_apply (freeMonoid_map_injective
      (Sum.map_injective.mpr ⟨Function.injective_id, hf⟩))]

/-- After renaming the unknowns along `f`, the coefficient of a letter `z_c` with `c` outside the
range of `f` vanishes. -/
theorem coeff_renameUnknowns_of_inr_of_notMem {ι₁ ι₂ : Type*} {f : ι₁ → ι₂}
    (P : MonoidAlgebra K (FreeMonoid (X ⊕ ι₁))) {c : ι₂} (hc : c ∉ Set.range f) :
    (renameUnknowns f P).coeff (FreeMonoid.of (Sum.inr c)) = 0 := by
  rw [renameUnknowns, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.coeff_mapDomain]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨w, hw⟩
  have := congrArg FreeMonoid.toList hw
  rw [FreeMonoid.toList_map, FreeMonoid.toList_of] at this
  obtain ⟨y, -, hy⟩ := List.map_eq_singleton_iff.mp this
  cases y with
  | inl x => simp at hy
  | inr b => exact hc ⟨b, by simpa using hy⟩

/-- Renaming the unknowns along an injective map preserves the two conditions of properness. -/
theorem coeff_renameUnknowns_eq_zero {ι₁ ι₂ : Type*} {f : ι₁ → ι₂} (hf : Function.Injective f)
    {P : MonoidAlgebra K (FreeMonoid (X ⊕ ι₁))} (h1 : P.coeff 1 = 0)
    (hz : ∀ j, P.coeff (FreeMonoid.of (Sum.inr j)) = 0) :
    (renameUnknowns f P).coeff 1 = 0 ∧
      ∀ c, (renameUnknowns f P).coeff (FreeMonoid.of (Sum.inr c)) = 0 := by
  refine ⟨?_, fun c => ?_⟩
  · rw [← map_one (FreeMonoid.map (Sum.map id f)), coeff_renameUnknowns_map hf, h1]
  · by_cases hc : c ∈ Set.range f
    · obtain ⟨b, rfl⟩ := hc
      have : (FreeMonoid.of (Sum.inr (f b)) : FreeMonoid (X ⊕ ι₂)) =
          FreeMonoid.map (Sum.map id f) (FreeMonoid.of (Sum.inr b)) := by
        simp
      rw [this, coeff_renameUnknowns_map hf, hz]
    · exact coeff_renameUnknowns_of_inr_of_notMem P hc

/-- A series `S` such that `S - ⟨S, 1⟩` is a component of the solution of a proper algebraic
system with unknowns indexed by any finite type is algebraic. -/
theorem isAlgebraicNC_of_isAlgSystemSolution {ι : Type*} [Finite ι]
    {p : ι → MonoidAlgebra K (FreeMonoid (X ⊕ ι))} {R : ι → NCPowerSeries X K}
    (hp : IsProperAlgebraicSystem p) (hR : IsAlgSystemSolution p R) (i : ι)
    {S : NCPowerSeries X K} (hRi : R i = S - algebraMap K (NCPowerSeries X K) (constantCoeff S)) :
    IsAlgebraicNC S := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨n, fun c => renameUnknowns e (p (e.symm c)), R ∘ e.symm, e i,
    fun c => coeff_renameUnknowns_eq_zero e.injective (hp _).1 (hp _).2,
    fun c => ⟨(hR _).1, ?_⟩, by simpa using hRi⟩
  have : (R ∘ e.symm) ∘ e = R := by
    funext a
    simp
  rw [substNC_renameUnknowns, this]
  exact (hR _).2

/-- A series `S` such that `S - ⟨S, 1⟩` is a `K`-linear combination `∑ c_a R_a` of the components
of the solution of a proper algebraic system is algebraic. -/
theorem isAlgebraicNC_of_sub_eq_sum_smul {ι : Type*} [Fintype ι]
    {p : ι → MonoidAlgebra K (FreeMonoid (X ⊕ ι))} {R : ι → NCPowerSeries X K}
    (hp : IsProperAlgebraicSystem p) (hR : IsAlgSystemSolution p R) (c : ι → K)
    {S : NCPowerSeries X K}
    (hS : S - algebraMap K (NCPowerSeries X K) (constantCoeff S) = ∑ a, c a • R a) :
    IsAlgebraicNC S := by
  have hq := fun a => coeff_renameUnknowns_eq_zero (Option.some_injective ι) (hp a).1 (hp a).2
  let q : Option ι → MonoidAlgebra K (FreeMonoid (X ⊕ Option ι)) := fun o =>
    o.elim (∑ a, c a • renameUnknowns some (p a)) fun a => renameUnknowns some (p a)
  let R' : Option ι → NCPowerSeries X K := fun o => o.elim (∑ a, c a • R a) R
  have hR' : R' ∘ some = R := rfl
  refine isAlgebraicNC_of_isAlgSystemSolution (p := q) (R := R') ?_ ?_ none hS.symm
  · rintro (_ | a)
    · refine ⟨?_, fun j => ?_⟩ <;>
        simp only [q, Option.elim_none, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
          MonoidAlgebra.coeff_smul, Finsupp.smul_apply, (hq _).1, (hq _).2, smul_zero,
          Finset.sum_const_zero]
    · exact hq a
  · rintro (_ | a)
    · refine ⟨?_, ?_⟩
      · simp only [R', Option.elim_none, map_sum, constantCoeff_smul, (hR _).1, mul_zero,
          Finset.sum_const_zero]
      · simp only [q, R', Option.elim_none, map_sum, map_smul, substNC_renameUnknowns, hR']
        exact Finset.sum_congr rfl fun a _ => by rw [← (hR a).2]
    · refine ⟨(hR a).1, ?_⟩
      simp only [q, R', Option.elim_some]
      rw [substNC_renameUnknowns, hR']
      exact (hR a).2

end Closure

/-- If `S ∈ K_rat⟨⟨X⟩⟩` and `T ∈ K_alg⟨⟨X⟩⟩`, then the Hadamard product
`S ⊙ T = ∑_w ⟨S, w⟩⟨T, w⟩ w` is algebraic, `S ⊙ T ∈ K_alg⟨⟨X⟩⟩` (Proposition 6.6.12, p. 208;
the alphabet `X` is finite, as throughout Section 6.6). -/
@[enumerative_combinatorics "prop_6_6_12"]
theorem isAlgebraicNC_hadamard {X K : Type*} [Field K] [Finite X] {S T : NCPowerSeries X K}
    (hS : S.IsRational) (hT : IsAlgebraicNC T) : IsAlgebraicNC (S.hadamard T) := by
  classical
  obtain ⟨m, -, μ, l, g, hSw⟩ := hS.isRecognizable
  obtain ⟨n, p, t, i₀, hp, ht, hti⟩ := hT
  obtain ⟨hp', hs⟩ := isProperAlgebraicSystem_matrixSystem_and_isAlgSystemSolution μ hp ht
  refine isAlgebraicNC_of_sub_eq_sum_smul hp' hs
    (fun a => if a.1 = i₀ then l a.2.1 * g a.2.2 else 0) ?_
  ext w
  have ht₀ : coeff w (t i₀) = coeff w T - if w = 1 then constantCoeff T else 0 := by
    rw [hti, coeff_sub, coeff_algebraMap]
  rw [coeff_sub, coeff_algebraMap, coeff_sum, Fintype.sum_prod_type]
  change _ = ∑ i, ∑ a : Fin m × Fin m,
    (if i = i₀ then l a.1 * g a.2 else 0) * (μ w a.1 a.2 * coeff w (t i))
  have hsum : ∑ i, ∑ a : Fin m × Fin m,
      (if i = i₀ then l a.1 * g a.2 else 0) * (μ w a.1 a.2 * coeff w (t i)) =
        dotProduct l ((μ w).mulVec g) * coeff w (t i₀) := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Fintype.sum_prod_type, dotProduct,
      Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, ht₀]
  by_cases hw : w = 1
  · subst hw
    simp [constantCoeff_eq_coeff_one]
  · rw [if_neg hw, if_neg hw, sub_zero, sub_zero, ← hSw w hw]
    rfl

end

end EnumerativeCombinatorics
