/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.TensorProductCharacter
public import EnumerativeCombinatorics.GLRepresentation.SchurWeyl.IsotypicDecomposition
public import EnumerativeCombinatorics.SymmetricGroupCharacter.FrobeniusFormulaPoly
public import EnumerativeCombinatorics.GLRepresentation.SchurWeyl.TensorPowerTrace
public import EnumerativeCombinatorics.SymmetricGroupCharacter.IrreducibleCharacter

/-!
# A polynomial representation of `GL(n, ℂ)` with character `s_λ(x_1, …, x_n)`

The existence half of Theorem A2.4 (Stanley, *Enumerative Combinatorics* Vol. 2, pp. 444-445):
for a representation `M` of `𝔖_k`, the space `F = Hom_{𝔖_k}(M, V^{⊗k})`, `V = ℂ^n`, of
`𝔖_k`-equivariant maps (with `𝔖_k` permuting the tensor factors) is a representation of `GL(V)`,
`A` acting by post-composition with `A^{⊗k}`; this is well defined because the two actions on
`V^{⊗k}` commute. It is polynomial and homogeneous of degree `k`, since the entries of `A^{⊗k}`
are the degree-`k` monomials in the entries of `A`.

Its character is computed through traces. For a finite group `G`, representations `σ` on `M`
and `ρ` on `U`, and `T ∈ End U` commuting with every `ρ(g)`, the space `Hom_G(M, U)` is the image
of the averaging projection `P f = |G|⁻¹ ∑_g ρ(g) f σ(g)⁻¹` of `Hom(M, U)`, so the trace of
`f ↦ T f` on it is the trace of `f ↦ T P f` on `Hom(M, U)`:
`|G|⁻¹ ∑_g tr σ(g⁻¹) · tr(ρ(g) T)`. For `M` with character `χ^μ`, `μ ⊢ k`, and
`A = diag(θ_1, …, θ_n)` this is `(1/k!) ∑_w χ^μ(w) p_{ρ(w)}(θ) = s_μ(θ)` by the Frobenius formula,
and a Laurent polynomial is determined by its values on `(ℂ*)^n`.

## Main definitions

* `EnumerativeCombinatorics.postcompRep`: the action by post-composition on intertwining maps of a
  monoid acting on the target compatibly with the group.
* `EnumerativeCombinatorics.schurWeylRep`: `Hom_{𝔖_k}(M, V^{⊗k})` as a representation of
  `GL(n, ℂ)`.

## Main results

* `EnumerativeCombinatorics.trace_postcomp`: the trace of post-composition on intertwining maps.
* `EnumerativeCombinatorics.isPolynomialRep_schurWeylRep`,
  `EnumerativeCombinatorics.isHomogeneousRep_schurWeylRep`,
  `EnumerativeCombinatorics.trace_schurWeylRep`,
  `EnumerativeCombinatorics.charLaurent_schurWeylRep`:
  `Hom_{𝔖_k}(M, V^{⊗k})` is polynomial, homogeneous of degree `k`, and has character `s_μ` when
  `M` has character `χ^μ`.
* `EnumerativeCombinatorics.exists_fdRep_charLaurent_eq_schurPoly`: for `ℓ(λ) ≤ n` there is a
  polynomial representation of `GL(n, ℂ)`, homogeneous of degree `|λ|`, with character
  `s_λ(x_1, …, x_n)`.

## References

* [R. Stanley, *Enumerative Combinatorics*, Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial Module

noncomputable section

/-! ## Traces on spaces of intertwining maps -/

section Intertwining

variable {k G M U : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup U] [Module k U]

/-- The trace of `f ↦ A ∘ f ∘ B` on `Hom(M, U)` is `tr A · tr B`. -/
theorem trace_llcomp_comp_lcomp [FiniteDimensional k M] [FiniteDimensional k U]
    (A : U →ₗ[k] U) (B : M →ₗ[k] M) :
    LinearMap.trace k (M →ₗ[k] U) (LinearMap.llcomp k M U U A ∘ₗ LinearMap.lcomp k U B) =
      LinearMap.trace k U A * LinearMap.trace k M B := by
  set e := dualTensorHomEquiv k M U
  have h : LinearMap.llcomp k M U U A ∘ₗ LinearMap.lcomp k U B =
      e.conj (TensorProduct.map (Module.Dual.transpose (R := k) B) A) := by
    rw [LinearEquiv.conj_apply]
    refine LinearMap.ext fun f => ?_
    obtain ⟨t, rfl⟩ := e.surjective f
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul φ u =>
      ext m
      simp [e, dualTensorHomEquiv, Module.Dual.transpose_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [h, LinearMap.trace_conj', LinearMap.trace_tensorProduct', LinearMap.trace_transpose',
    mul_comm]

section Monoid

variable [Monoid G] (σ : Representation k G M) (ρ : Representation k G U)

/-- Post-composition `f ↦ T ∘ f` by an endomorphism `T` of `U` commuting with the action of `G`,
as an endomorphism of the space of intertwining maps `M → U`. -/
def postcomp (T : U →ₗ[k] U) (hT : ∀ g, Commute (ρ g) T) :
    σ.IntertwiningMap ρ →ₗ[k] σ.IntertwiningMap ρ where
  toFun f := ⟨T ∘ₗ f.toLinearMap, fun g => by
    ext x
    have h := LinearMap.congr_fun (f.isIntertwining' g) x
    simp only [LinearMap.comp_apply] at h ⊢
    rw [h]
    exact (LinearMap.congr_fun (hT g).eq (f.toLinearMap x)).symm⟩
  map_add' _ _ := by
    apply Representation.IntertwiningMap.ext
    ext x
    simp
  map_smul' _ _ := by
    apply Representation.IntertwiningMap.ext
    ext x
    simp

/-- The underlying linear map of `postcomp σ ρ T hT f` is `T ∘ f`. -/
@[simp]
theorem intertwiningMapInclusion_postcomp (T : U →ₗ[k] U) (hT : ∀ g, Commute (ρ g) T)
    (f : σ.IntertwiningMap ρ) :
    intertwiningMapInclusion σ ρ (postcomp σ ρ T hT f) = T ∘ₗ f.toLinearMap := rfl

/-- If a monoid `H` acts on `U` commuting with the action of `G`, then `H` acts on the space of
intertwining maps `M → U` by post-composition. -/
def postcompRep {H : Type*} [Monoid H] (τ : Representation k H U)
    (hτ : ∀ g h, Commute (ρ g) (τ h)) : Representation k H (σ.IntertwiningMap ρ) where
  toFun h := postcomp σ ρ (τ h) fun g => hτ g h
  map_one' := by
    ext f x
    simp [postcomp]
  map_mul' h h' := by
    ext f x
    simp [postcomp]

/-- `postcompRep σ ρ τ hτ h` is post-composition by `τ h`. -/
theorem postcompRep_apply {H : Type*} [Monoid H] (τ : Representation k H U)
    (hτ : ∀ g h, Commute (ρ g) (τ h)) (h : H) :
    postcompRep σ ρ τ hτ h = postcomp σ ρ (τ h) fun g => hτ g h := rfl

end Monoid

section Finite

variable [Group G] [Fintype G] (σ : Representation k G M) (ρ : Representation k G U)

/-- The sum `∑_g ρ(g) ∘ f ∘ σ(g)⁻¹` intertwines `σ` and `ρ`. -/
theorem sum_comp_comp_inv_comp (f : M →ₗ[k] U) (h : G) :
    (∑ g : G, ρ g ∘ₗ f ∘ₗ σ g⁻¹) ∘ₗ σ h = ρ h ∘ₗ ∑ g : G, ρ g ∘ₗ f ∘ₗ σ g⁻¹ := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
  simp [← Module.End.mul_apply, ← map_mul]

variable [Invertible (Fintype.card G : k)]

/-- The averaging projection `f ↦ |G|⁻¹ ∑_g ρ(g) ∘ f ∘ σ(g)⁻¹` of `Hom(M, U)` onto the
intertwining maps. -/
def averageIntertwining : (M →ₗ[k] U) →ₗ[k] σ.IntertwiningMap ρ where
  toFun f := ⟨⅟(Fintype.card G : k) • ∑ g : G, ρ g ∘ₗ f ∘ₗ σ g⁻¹, fun h => by
    rw [LinearMap.smul_comp, sum_comp_comp_inv_comp, LinearMap.comp_smul]⟩
  map_add' f f' := by
    ext x
    simp [LinearMap.comp_add, LinearMap.add_comp, Finset.sum_add_distrib, smul_add]
  map_smul' c f := by
    ext x
    simp [Finset.smul_sum, smul_comm c]

/-- The averaging projection fixes every intertwining map. -/
theorem averageIntertwining_intertwiningMapInclusion (f : σ.IntertwiningMap ρ) :
    averageIntertwining σ ρ (intertwiningMapInclusion σ ρ f) = f := by
  apply Representation.IntertwiningMap.ext
  change ⅟(Fintype.card G : k) • ∑ g : G, ρ g ∘ₗ f.toLinearMap ∘ₗ σ g⁻¹ = f.toLinearMap
  have : ∀ g : G, ρ g ∘ₗ f.toLinearMap ∘ₗ σ g⁻¹ = f.toLinearMap := fun g => by
    ext x
    simp [← f.isIntertwining]
  simp only [this, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul, invOf_mul_self, one_smul]

/-- The underlying linear map of the average of `f` is `|G|⁻¹ ∑_g ρ(g) ∘ f ∘ σ(g)⁻¹`. -/
@[simp]
theorem averageIntertwining_toLinearMap (f : M →ₗ[k] U) :
    (averageIntertwining σ ρ f).toLinearMap = ⅟(Fintype.card G : k) • ∑ g : G, ρ g ∘ₗ f ∘ₗ σ g⁻¹ :=
  rfl

/-- The trace of post-composition by `T` on the intertwining maps `M → U`:
`tr(f ↦ T ∘ f) = |G|⁻¹ ∑_g tr σ(g⁻¹) · tr(ρ(g) ∘ T)`. -/
theorem trace_postcomp [FiniteDimensional k M] [FiniteDimensional k U]
    (T : U →ₗ[k] U) (hT : ∀ g, Commute (ρ g) T) :
    LinearMap.trace k (σ.IntertwiningMap ρ) (postcomp σ ρ T hT) =
      ⅟(Fintype.card G : k) *
        ∑ g : G, LinearMap.trace k M (σ g⁻¹) * LinearMap.trace k U (ρ g ∘ₗ T) := by
  set ι := intertwiningMapInclusion σ ρ
  set π := averageIntertwining σ ρ
  have hπι : π ∘ₗ ι = LinearMap.id :=
    LinearMap.ext (averageIntertwining_intertwiningMapInclusion σ ρ)
  have h1 : postcomp σ ρ T hT = (postcomp σ ρ T hT ∘ₗ π) ∘ₗ ι := by
    rw [LinearMap.comp_assoc, hπι, LinearMap.comp_id]
  have h2 : ι ∘ₗ (postcomp σ ρ T hT ∘ₗ π) = ⅟(Fintype.card G : k) •
      ∑ g : G, LinearMap.llcomp k M U U (ρ g ∘ₗ T) ∘ₗ LinearMap.lcomp k U (σ g⁻¹) := by
    ext f x
    simp only [ι, π, LinearMap.comp_apply, intertwiningMapInclusion_postcomp,
      averageIntertwining_toLinearMap, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
      map_sum, LinearMap.llcomp_apply, LinearMap.lcomp_apply]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Module.End.mul_apply, ← (hT g).eq, Module.End.mul_apply]
  rw [h1, LinearMap.trace_comp_comm', h2, map_smul, map_sum, smul_eq_mul]
  simp_rw [trace_llcomp_comp_lcomp, mul_comm (LinearMap.trace k U _)]

end Finite

end Intertwining

/-! ## Polynomial maps on `GL(n, ℂ)` -/

section Polynomial

variable {n : ℕ} {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- A map `F : GL(n, ℂ) → W` is polynomial: every linear functional applied to `F` is a
polynomial in the matrix entries. -/
def IsPolynomialMap (F : GL (Fin n) ℂ → W) : Prop :=
  ∀ ℓ : Module.Dual ℂ W, ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
    ∀ g, ℓ (F g) = eval (glEntries g) p

/-- Composing a polynomial map with a linear map gives a polynomial map. -/
theorem IsPolynomialMap.linearMap_comp {F : GL (Fin n) ℂ → W} (hF : IsPolynomialMap F)
    (L : W →ₗ[ℂ] W') : IsPolynomialMap fun g => L (F g) :=
  fun ℓ => hF (ℓ ∘ₗ L)

/-- A finite sum `g ↦ ∑_i p_i(g) • w_i` with polynomial coefficients `p_i` in the matrix entries
is a polynomial map. -/
theorem isPolynomialMap_sum_smul {ι : Type*} [Fintype ι] (p : ι → MvPolynomial (Fin n × Fin n) ℂ)
    (w : ι → W) : IsPolynomialMap fun g : GL (Fin n) ℂ => ∑ i, eval (glEntries g) (p i) • w i :=
  fun ℓ => ⟨∑ i, C (ℓ (w i)) * p i, fun g => by simp [mul_comm]⟩

/-- A representation is polynomial exactly when each of its orbit maps `g ↦ ρ(g) v` is. -/
theorem isPolynomialRep_iff_isPolynomialMap {ρ : Representation ℂ (GL (Fin n) ℂ) W} :
    IsPolynomialRep ρ ↔ ∀ v, IsPolynomialMap fun g => ρ g v :=
  ⟨fun h v ℓ => h v ℓ, fun h v ℓ => h v ℓ⟩

/-- A representation whose matrix-valued map `g ↦ ρ(g)` is polynomial is polynomial. -/
theorem isPolynomialRep_of_isPolynomialMap {ρ : Representation ℂ (GL (Fin n) ℂ) W}
    (h : IsPolynomialMap fun g => ρ g) : IsPolynomialRep ρ :=
  isPolynomialRep_iff_isPolynomialMap.2 fun v =>
    h.linearMap_comp (LinearMap.applyₗ (R := ℂ) v)

end Polynomial

/-! ## The tensor power `V^{⊗k}` -/

section TensorPow

variable {n : ℕ}

/-- The action of `g` on `ℂ^n` is `∑_{i,j} g_{ij} E_{ij}`, with `E_{ij}` the matrix units. -/
theorem stdRep_eq_sum (g : GL (Fin n) ℂ) :
    stdRep n g = ∑ ij : Fin n × Fin n,
      glEntries g ij • Matrix.toLin' (Matrix.single ij.1 ij.2 (1 : ℂ)) := by
  calc stdRep n g = Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℂ) := rfl
    _ = Matrix.toLin' (∑ ij : Fin n × Fin n,
          glEntries g ij • Matrix.single ij.1 ij.2 (1 : ℂ)) := by
      congr 1
      rw [Fintype.sum_prod_type]
      simp only [Matrix.smul_single, smul_eq_mul, mul_one, glEntries]
      exact Matrix.matrix_eq_sum_single _
    _ = _ := by simp only [map_sum, map_smul]

/-- The action of `g` on `V^{⊗k}` is `g^{⊗k}`. -/
theorem tensorPowRep_apply (k : ℕ) (g : GL (Fin n) ℂ) :
    tensorPowRep n k g = PiTensorProduct.map fun _ => stdRep n g := rfl

/-- The entries of `g^{⊗k}` are the degree-`k` monomials `∏_i g_{r_i}` in the entries of `g`. -/
theorem tensorPowRep_eq_sum (k : ℕ) (g : GL (Fin n) ℂ) :
    tensorPowRep n k g = ∑ r : Fin k → Fin n × Fin n, (∏ i, glEntries g (r i)) •
      PiTensorProduct.map fun i => Matrix.toLin' (Matrix.single (r i).1 (r i).2 (1 : ℂ)) := by
  rw [tensorPowRep_apply, ← PiTensorProduct.mapMultilinear_apply]
  simp only [stdRep_eq_sum, MultilinearMap.map_sum, MultilinearMap.map_smul_univ,
    PiTensorProduct.mapMultilinear_apply]

/-- The map `g ↦ g^{⊗k}` is polynomial in the entries of `g`. -/
theorem isPolynomialMap_tensorPowRep (k : ℕ) :
    IsPolynomialMap fun g : GL (Fin n) ℂ => tensorPowRep n k g := by
  have h := isPolynomialMap_sum_smul (n := n) (fun r : Fin k → Fin n × Fin n => ∏ i, X (r i))
    fun r => PiTensorProduct.map fun i => Matrix.toLin' (Matrix.single (r i).1 (r i).2 (1 : ℂ))
  simp only [map_prod, eval_X] at h
  simpa only [tensorPowRep_eq_sum] using h

/-- The diagonal action of `GL(V)` on `V^{⊗k}` is polynomial. -/
theorem isPolynomialRep_tensorPowRep (k : ℕ) : IsPolynomialRep (tensorPowRep n k) :=
  isPolynomialRep_of_isPolynomialMap (isPolynomialMap_tensorPowRep k)

/-- The action of `(α · I) g` on `ℂ^n` is `α` times the action of `g`. -/
theorem stdRep_scalarGL_mul (α : ℂˣ) (g : GL (Fin n) ℂ) :
    stdRep n (scalarGL α * g) = (α : ℂ) • stdRep n g := by
  change Matrix.toLin' (((scalarGL α : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      (g : Matrix (Fin n) (Fin n) ℂ)) = (α : ℂ) • Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℂ)
  have : ((scalarGL α : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.scalar (Fin n) (α : ℂ) := rfl
  rw [this, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, map_smul]

/-- The diagonal action of `GL(V)` on `V^{⊗k}` is homogeneous of degree `k`. -/
theorem isHomogeneousRep_tensorPowRep (k : ℕ) : IsHomogeneousRep (tensorPowRep n k) k := by
  intro α g
  rw [tensorPowRep_apply, tensorPowRep_apply, ← PiTensorProduct.mapMultilinear_apply,
    ← PiTensorProduct.mapMultilinear_apply]
  simp only [stdRep_scalarGL_mul, MultilinearMap.map_smul_univ, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, zpow_natCast, Units.val_pow_eq_pow_val]

end TensorPow

/-! ## Post-composition representations of `GL(n, ℂ)` -/

section PostcompGL

variable {n : ℕ} {G M U : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup U] [Module ℂ U]

/-- For a finite group `G`, post-composition by a polynomial action is polynomial. -/
theorem isPolynomialRep_postcompRep [Group G] [Finite G] (σ : Representation ℂ G M)
    (ρ : Representation ℂ G U) (τ : Representation ℂ (GL (Fin n) ℂ) U)
    (hτ : ∀ g h, Commute (ρ g) (τ h)) (h : IsPolynomialMap fun g => τ g) :
    IsPolynomialRep (postcompRep σ ρ τ hτ) := by
  have := Fintype.ofFinite G
  have : Invertible (Fintype.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  intro v f
  have key : ∀ g, postcompRep σ ρ τ hτ g v =
      averageIntertwining σ ρ (LinearMap.lcomp ℂ U v.toLinearMap (τ g)) := fun g => by
    rw [postcompRep_apply, ← averageIntertwining_intertwiningMapInclusion σ ρ (postcomp _ _ _ _ v),
      intertwiningMapInclusion_postcomp]
    rfl
  obtain ⟨p, hp⟩ := h (f ∘ₗ averageIntertwining σ ρ ∘ₗ LinearMap.lcomp ℂ U v.toLinearMap)
  exact ⟨p, fun g => by rw [key]; exact hp g⟩

/-- Post-composition by a homogeneous action of degree `m` is homogeneous of degree `m`. -/
theorem isHomogeneousRep_postcompRep [Monoid G] (σ : Representation ℂ G M)
    (ρ : Representation ℂ G U) (τ : Representation ℂ (GL (Fin n) ℂ) U)
    (hτ : ∀ g h, Commute (ρ g) (τ h)) {m : ℤ} (h : IsHomogeneousRep τ m) :
    IsHomogeneousRep (postcompRep σ ρ τ hτ) m := by
  intro α g
  ext f x
  simp [postcompRep_apply, postcomp, h α g]

end PostcompGL

/-! ## The representation `Hom_{𝔖_k}(M, V^{⊗k})` -/

section SchurWeyl

variable {n : ℕ}

variable (n) in
/-- The representation `F = Hom_{𝔖_k}(M, V^{⊗k})` of `GL(V)`, `V = ℂ^n` (p. 444): the
`𝔖_k`-equivariant maps from a representation `M` of `𝔖_k` to `V^{⊗k}` (with `𝔖_k` permuting the
factors), with `A ∈ GL(V)` acting by post-composition with `A^{⊗k}`. -/
def schurWeylRep {k : ℕ} (M : FDRep ℂ (Equiv.Perm (Fin k))) : FDRep ℂ (GL (Fin n) ℂ) :=
  FDRep.of (postcompRep M.ρ (permTensorPowRep n k) (tensorPowRep n k)
    fun w g => commute_permTensorPowRep_tensorPowRep k w g)

/-- The action on `Hom_{𝔖_k}(M, V^{⊗k})` is post-composition with `A^{⊗k}`. -/
theorem schurWeylRep_ρ {k : ℕ} (M : FDRep ℂ (Equiv.Perm (Fin k))) :
    (schurWeylRep n M).ρ = postcompRep M.ρ (permTensorPowRep n k) (tensorPowRep n k)
      fun w g => commute_permTensorPowRep_tensorPowRep k w g :=
  FDRep.of_ρ' _

/-- The representation `Hom_{𝔖_k}(M, V^{⊗k})` of `GL(V)` is polynomial. -/
theorem isPolynomialRep_schurWeylRep {k : ℕ} (M : FDRep ℂ (Equiv.Perm (Fin k))) :
    IsPolynomialRep (schurWeylRep n M).ρ := by
  rw [schurWeylRep_ρ]
  exact isPolynomialRep_postcompRep _ _ _ _ (isPolynomialMap_tensorPowRep k)

/-- The representation `Hom_{𝔖_k}(M, V^{⊗k})` of `GL(V)` is homogeneous of degree `k`. -/
theorem isHomogeneousRep_schurWeylRep {k : ℕ} (M : FDRep ℂ (Equiv.Perm (Fin k))) :
    IsHomogeneousRep (schurWeylRep n M).ρ k := by
  rw [schurWeylRep_ρ]
  exact isHomogeneousRep_postcompRep _ _ _ _ (isHomogeneousRep_tensorPowRep k)

/-- The trace of `A ∈ GL(V)` on `Hom_{𝔖_k}(M, V^{⊗k})`:
`(1/k!) ∑_w χ_M(w⁻¹) tr(w ∘ A^{⊗k})`. -/
theorem trace_schurWeylRep {k : ℕ} (M : FDRep ℂ (Equiv.Perm (Fin k))) (g : GL (Fin n) ℂ) :
    LinearMap.trace ℂ (schurWeylRep n M) ((schurWeylRep n M).ρ g) =
      ((k.factorial : ℂ))⁻¹ * ∑ w : Equiv.Perm (Fin k), M.character w⁻¹ *
        LinearMap.trace ℂ (TensorPow n k) (permTensorPowRep n k w ∘ₗ tensorPowRep n k g) := by
  have : Invertible (Fintype.card (Equiv.Perm (Fin k)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  change LinearMap.trace ℂ (Representation.IntertwiningMap M.ρ (permTensorPowRep n k))
    (postcomp M.ρ (permTensorPowRep n k) (tensorPowRep n k g)
      fun w => commute_permTensorPowRep_tensorPowRep k w g) = _
  rw [trace_postcomp, invOf_eq_inv, Fintype.card_perm, Fintype.card_fin]
  rfl

/-- If `M` has character `χ^μ`, then `Hom_{𝔖_k}(M, V^{⊗k})` has character `s_μ(x_1, …, x_n)`. -/
theorem charLaurent_schurWeylRep {k : ℕ} (μ : k.Partition) (M : FDRep ℂ (Equiv.Perm (Fin k)))
    (hM : ∀ w, M.character w = ((chi μ w : ℤ) : ℂ)) :
    charLaurent (schurWeylRep n M).ρ = toLaurentMv n (schurPoly ℂ n (youngDiagramOf μ)) := by
  refine eq_of_laurentEval_eq fun θ => ?_
  have hθ := areEigenvalues_diagGL θ
  rw [laurentEval_charLaurent_eq_trace
      (isRationalRep_of_isPolynomialRep (isPolynomialRep_schurWeylRep M)) hθ,
    laurentEval_toLaurentMv, schurPoly_eq_sum_chi_smul_psumPart, trace_schurWeylRep]
  simp only [hM, chi_inv, trace_permTensorPowRep_comp_tensorPowRep k _ _ θ hθ,
    MvPolynomial.smul_eval, map_sum]

/-- For `ℓ(λ) ≤ n` there is a polynomial representation of `GL(n, ℂ)`, homogeneous of degree
`|λ|`, with character `s_λ(x_1, …, x_n)`: `Hom_{𝔖_k}(M^λ, V^{⊗k})`, `k = |λ|`
(pp. 444-445). -/
theorem exists_fdRep_charLaurent_eq_schurPoly (lam : YoungDiagram) (_hlam : lam.colLen 0 ≤ n) :
    ∃ X : FDRep ℂ (GL (Fin n) ℂ), IsPolynomialRep X.ρ ∧
      IsHomogeneousRep X.ρ (lam.cells.card : ℤ) ∧
      charLaurent X.ρ = toLaurentMv n (schurPoly ℂ n lam) := by
  -- The construction needs no bound on `ℓ(λ)`: for `ℓ(λ) > n` both characters are `0`.
  obtain ⟨μ, hμ⟩ := exists_youngDiagramOf_eq lam rfl
  obtain ⟨M, -, hM⟩ := exists_simple_character_eq_chi μ
  refine ⟨schurWeylRep n M, isPolynomialRep_schurWeylRep M, isHomogeneousRep_schurWeylRep M, ?_⟩
  rw [charLaurent_schurWeylRep μ M hM, hμ]

end SchurWeyl

end

end EnumerativeCombinatorics
