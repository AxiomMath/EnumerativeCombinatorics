/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Maschke
public import EnumerativeCombinatorics.SymmetricGroupCharacter.Representation

/-!
# The isotypic decomposition of a representation of a finite group

Let `G` be a finite group, `ρ` a finite-dimensional complex representation of `G` on `V`, and
`U : ι → FDRep ℂ G` a finite family of simple representations, pairwise non-isomorphic, such that
every simple finite-dimensional complex representation of `G` is isomorphic to some `U i`. Write
`F i = Hom_G(U i, V)` (`EnumerativeCombinatorics.HomRep ρ (U i)`). We prove:

* the evaluation map `⊕ᵢ U i ⊗ F i → V`, `u ⊗ f ↦ f u`, is a linear equivalence
  (`EnumerativeCombinatorics.isotypicEvalEquiv`), equivariant for `G` acting on the `U i`
  (`EnumerativeCombinatorics.isotypicEvalEquiv_rTensor`);
* an endomorphism `T` of `V` commuting with every `ρ g` acts on each `F i` by `f ↦ T ∘ f`
  (`EnumerativeCombinatorics.postComp`), and `T ↦ (T ∘ -)ᵢ` is an algebra isomorphism
  from the centralizer of `ρ` onto `Πᵢ End(F i)`
  (`EnumerativeCombinatorics.centralizerAlgEquiv`), intertwined by the evaluation map with
  `⊕ᵢ id ⊗ (T ∘ -)` (`EnumerativeCombinatorics.isotypicEvalEquiv_postComp`);
* consequently the only subspaces of `F i` stable under every `T ∘ -` are `⊥` and `⊤`
  (`EnumerativeCombinatorics.eq_bot_or_eq_top_of_postComp_mem`).

The bijectivity of the evaluation map is proved by induction on `dim V`: for `V` irreducible it
follows from Schur's lemma, and otherwise Maschke's theorem splits `V` into two smaller
subrepresentations, with which the evaluation map is compatible.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section Intertwining

variable {k G M U : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup U] [Module k U]
  [Monoid G] (σ : Representation k G M) (ρ : Representation k G U)

/-- The inclusion of the intertwining maps `M → U` into all linear maps `M → U`. -/
def intertwiningMapInclusion : σ.IntertwiningMap ρ →ₗ[k] (M →ₗ[k] U) where
  toFun f := f.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The inclusion sends an intertwining map to its underlying linear map. -/
@[simp]
theorem intertwiningMapInclusion_apply (f : σ.IntertwiningMap ρ) :
    intertwiningMapInclusion σ ρ f = f.toLinearMap := rfl

end Intertwining

section

open CategoryTheory Module
open scoped TensorProduct

noncomputable section

variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V)

/-- `Hom_G(W, V)`: the space of linear maps `W → V` intertwining `W.ρ` and `ρ`. -/
abbrev HomRep (W : FDRep ℂ G) : Type :=
  Representation.IntertwiningMap (W.ρ : Representation ℂ G W) ρ

/-- The evaluation map `U ⊗ Hom_G(U, V) → V`, `u ⊗ f ↦ f u`. -/
def evalTensor (U : FDRep ℂ G) : U ⊗[ℂ] HomRep ρ U →ₗ[ℂ] V :=
  TensorProduct.lift (intertwiningMapInclusion U.ρ ρ).flip

variable {ι : Type} [Fintype ι] (U : ι → FDRep ℂ G)

/-- The evaluation map `⊕ᵢ U i ⊗ Hom_G(U i, V) → V`, `u ⊗ f ↦ f u` on the `i`-th summand. -/
def isotypicEval : (Π i, U i ⊗[ℂ] HomRep ρ (U i)) →ₗ[ℂ] V :=
  ∑ i, evalTensor ρ (U i) ∘ₗ LinearMap.proj i

/-- The evaluation map sends `u ⊗ f` to `f u`. -/
theorem evalTensor_tmul (U : FDRep ℂ G) (u : U) (f : HomRep ρ U) :
    evalTensor ρ U (u ⊗ₜ f) = f u := rfl

/-- The evaluation map is the sum of the evaluation maps on the summands. -/
theorem isotypicEval_apply (x : Π i, U i ⊗[ℂ] HomRep ρ (U i)) :
    isotypicEval ρ U x = ∑ i, evalTensor ρ (U i) (x i) := by
  simp [isotypicEval]

/-- On the `i`-th summand, the evaluation map is the evaluation map for `U i`. -/
theorem isotypicEval_single [DecidableEq ι] (i : ι) (x : U i ⊗[ℂ] HomRep ρ (U i)) :
    isotypicEval ρ U (Pi.single i x) = evalTensor ρ (U i) x := by
  rw [isotypicEval_apply,
    Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero]) (by simp),
    Pi.single_eq_same]

section

variable {ρ} {V₁ : Type} [AddCommGroup V₁] [Module ℂ V₁] {σ : Representation ℂ G V₁}

/-- Post-composition with an intertwining map `φ : ρ → σ`, from `Hom_G(W, V)` to
`Hom_G(W, V₁)`. -/
def homComp (φ : ρ.IntertwiningMap σ) (W : FDRep ℂ G) : HomRep ρ W →ₗ[ℂ] HomRep σ W where
  toFun f := φ.comp f
  map_add' f g := by ext u; exact map_add φ (f u) (g u)
  map_smul' c f := by ext u; exact map_smul φ c (f u)

/-- Post-composition with `φ` sends `f` to `u ↦ φ (f u)`. -/
@[simp]
theorem homComp_apply (φ : ρ.IntertwiningMap σ) (W : FDRep ℂ G) (f : HomRep ρ W) (u : W) :
    homComp φ W f u = φ (f u) := rfl

/-- The evaluation map for `U` intertwines `id ⊗ (φ ∘ -)` with `φ`. -/
theorem evalTensor_homComp (φ : ρ.IntertwiningMap σ) (W : FDRep ℂ G)
    (y : W ⊗[ℂ] HomRep ρ W) :
    evalTensor σ W (LinearMap.lTensor _ (homComp φ W) y) = φ (evalTensor ρ W y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul u f => rfl
  | add y z hy hz => simp only [map_add, hy, hz]

/-- The evaluation map intertwines `⊕ᵢ id ⊗ (φ ∘ -)` with `φ`. -/
theorem isotypicEval_homComp (φ : ρ.IntertwiningMap σ) (x : Π i, U i ⊗[ℂ] HomRep ρ (U i)) :
    isotypicEval σ U (fun i => LinearMap.lTensor _ (homComp φ (U i)) (x i)) =
      φ (isotypicEval ρ U x) := by
  simp only [isotypicEval_apply, map_sum, evalTensor_homComp]

/-- The evaluation map for `W` intertwines `W.ρ g ⊗ id` with `ρ g`. -/
theorem evalTensor_rTensor (W : FDRep ℂ G) (g : G) (y : W ⊗[ℂ] HomRep ρ W) :
    evalTensor ρ W (LinearMap.rTensor _ (W.ρ g) y) = ρ g (evalTensor ρ W y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul u f => exact Representation.IntertwiningMap.isIntertwining _ _ f g u
  | add y z hy hz => simp only [map_add, hy, hz]

/-- If `V` is the sum of retracts `V₁` and `V₂`, then the evaluation map for `V` is bijective as
soon as those for `V₁` and `V₂` are. -/
theorem isotypicEval_bijective_of_add {V₂ : Type} [AddCommGroup V₂] [Module ℂ V₂]
    {τ : Representation ℂ G V₂} (i₁ : σ.IntertwiningMap ρ) (p₁ : ρ.IntertwiningMap σ)
    (i₂ : τ.IntertwiningMap ρ) (p₂ : ρ.IntertwiningMap τ)
    (h : ∀ v, i₁ (p₁ v) + i₂ (p₂ v) = v) (h₁ : Function.Bijective (isotypicEval σ U))
    (h₂ : Function.Bijective (isotypicEval τ U)) :
    Function.Bijective (isotypicEval ρ U) := by
  have hid : ∀ W : FDRep ℂ G,
      homComp i₁ W ∘ₗ homComp p₁ W + homComp i₂ W ∘ₗ homComp p₂ W = LinearMap.id := by
    intro W
    ext f u
    exact h (f u)
  have hx : ∀ x : Π i, U i ⊗[ℂ] HomRep ρ (U i),
      x = (fun i => LinearMap.lTensor _ (homComp i₁ (U i))
          (LinearMap.lTensor _ (homComp p₁ (U i)) (x i))) +
        (fun i => LinearMap.lTensor _ (homComp i₂ (U i))
          (LinearMap.lTensor _ (homComp p₂ (U i)) (x i))) := by
    intro x
    funext i
    rw [Pi.add_apply, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply,
      ← LinearMap.add_apply, ← LinearMap.lTensor_add, hid, LinearMap.lTensor_id,
      LinearMap.id_apply]
  refine ⟨(injective_iff_map_eq_zero (isotypicEval ρ U)).2 fun x hx0 => ?_, fun v => ?_⟩
  · have e₁ : (fun i => LinearMap.lTensor _ (homComp p₁ (U i)) (x i)) = 0 :=
      (injective_iff_map_eq_zero (isotypicEval σ U)).1 h₁.1 _
        (by rw [isotypicEval_homComp, hx0, map_zero])
    have e₂ : (fun i => LinearMap.lTensor _ (homComp p₂ (U i)) (x i)) = 0 :=
      (injective_iff_map_eq_zero (isotypicEval τ U)).1 h₂.1 _
        (by rw [isotypicEval_homComp, hx0, map_zero])
    rw [hx x]
    funext i
    have f₁ := congrFun e₁ i
    have f₂ := congrFun e₂ i
    simp only [Pi.zero_apply] at f₁ f₂
    simp [f₁, f₂]
  · obtain ⟨y₁, hy₁⟩ := h₁.2 (p₁ v)
    obtain ⟨y₂, hy₂⟩ := h₂.2 (p₂ v)
    refine ⟨(fun i => LinearMap.lTensor _ (homComp i₁ (U i)) (y₁ i)) +
      (fun i => LinearMap.lTensor _ (homComp i₂ (U i)) (y₂ i)), ?_⟩
    rw [map_add, isotypicEval_homComp, isotypicEval_homComp, hy₁, hy₂, h]

/-- The inclusion of a subrepresentation, as an intertwining map. -/
def subrepIncl (a : Subrepresentation ρ) : a.toRepresentation.IntertwiningMap ρ :=
  ⟨a.toSubmodule.subtype, fun _ => rfl⟩

/-- The inclusion of a subrepresentation sends an element to itself, viewed in `V`. -/
@[simp]
theorem subrepIncl_apply (a : Subrepresentation ρ) (x : a.toSubmodule) :
    subrepIncl a x = (x : V) := rfl

/-- The projection onto a subrepresentation along a complementary one. -/
def subrepProj (a b : Subrepresentation ρ) (h : IsCompl a.toSubmodule b.toSubmodule) :
    ρ.IntertwiningMap a.toRepresentation where
  toLinearMap := Submodule.projectionOnto _ _ h
  isIntertwining' g := by
    ext v
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1
      (h.sup_eq_top ▸ Submodule.mem_top : v ∈ a.toSubmodule ⊔ b.toSubmodule)
    have ex : Submodule.projectionOnto _ _ h x = ⟨x, hx⟩ :=
      Submodule.projectionOnto_apply_left h ⟨x, hx⟩
    have ey : Submodule.projectionOnto _ _ h y = 0 :=
      Submodule.projectionOnto_apply_right h ⟨y, hy⟩
    have egx : Submodule.projectionOnto _ _ h (ρ g x) =
        ⟨ρ g x, a.apply_mem_toSubmodule g hx⟩ :=
      Submodule.projectionOnto_apply_left h ⟨_, a.apply_mem_toSubmodule g hx⟩
    have egy : Submodule.projectionOnto _ _ h (ρ g y) = 0 :=
      Submodule.projectionOnto_apply_right h ⟨_, b.apply_mem_toSubmodule g hy⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, map_add, ex, ey, egx, egy, add_zero,
      map_zero]
    rfl

/-- For complementary subrepresentations `a` and `b`, every `v` is the sum of its projections
onto `a` along `b` and onto `b` along `a`. -/
theorem subrepIncl_subrepProj_add (a b : Subrepresentation ρ)
    (h : IsCompl a.toSubmodule b.toSubmodule) (v : V) :
    subrepIncl a (subrepProj a b h v) + subrepIncl b (subrepProj b a h.symm v) = v := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1
    (h.sup_eq_top ▸ Submodule.mem_top : v ∈ a.toSubmodule ⊔ b.toSubmodule)
  have ex : Submodule.projectionOnto _ _ h x = ⟨x, hx⟩ :=
    Submodule.projectionOnto_apply_left h ⟨x, hx⟩
  have ey : Submodule.projectionOnto _ _ h y = 0 :=
    Submodule.projectionOnto_apply_right h ⟨y, hy⟩
  have fx : Submodule.projectionOnto _ _ h.symm x = 0 :=
    Submodule.projectionOnto_apply_right h.symm ⟨x, hx⟩
  have fy : Submodule.projectionOnto _ _ h.symm y = ⟨y, hy⟩ :=
    Submodule.projectionOnto_apply_left h.symm ⟨y, hy⟩
  change ((Submodule.projectionOnto _ _ h (x + y) : a.toSubmodule) : V) +
    ((Submodule.projectionOnto _ _ h.symm (x + y) : b.toSubmodule) : V) = x + y
  simp [ex, ey, fx, fy]

variable [Finite G] [∀ i, Simple (U i)]

/-- The evaluation map for an irreducible finite-dimensional representation is bijective. -/
theorem isotypicEval_bijective_of_isIrreducible [FiniteDimensional ℂ V]
    (hdist : ∀ i j, Nonempty (U i ≅ U j) → i = j)
    (hcomplete : ∀ W : FDRep ℂ G, Simple W → ∃ i, Nonempty (W ≅ U i))
    (hirr : ρ.IsIrreducible) : Function.Bijective (isotypicEval ρ U) := by
  classical
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  have hS : Simple (FDRep.of ρ) :=
    EnumerativeCombinatorics.simple_of_isIrreducible _ (by rwa [FDRep.of_ρ'])
  obtain ⟨i₀, ⟨e⟩⟩ := hcomplete _ hS
  have hrank : ∀ i, finrank ℂ (HomRep ρ (U i)) = if i = i₀ then 1 else 0 := by
    intro i
    have hL : finrank ℂ (U i ⟶ FDRep.of ρ) = finrank ℂ (HomRep ρ (U i)) :=
      ((FDRep.forget₂HomLinearEquiv (U i) (FDRep.of ρ)).symm.trans
        (Rep.homLinearEquiv _ _)).finrank_eq
    rw [← hL, FDRep.finrank_hom_simple_simple]
    congr 1
    exact propext ⟨fun ⟨f⟩ => hdist i i₀ ⟨f ≪≫ e⟩, fun h => h ▸ ⟨e.symm⟩⟩
  let L : V ≃ₗ[ℂ] U i₀ := FDRep.isoToLinearEquiv e
  have hdim : finrank ℂ (Π i, U i ⊗[ℂ] HomRep ρ (U i)) = finrank ℂ V := by
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_tensorProduct, hrank, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact L.finrank_eq.symm
  let f : HomRep ρ (U i₀) :=
    ⟨L.symm.toLinearMap, fun g => by
      ext u
      have h1 := FDRep.Iso.conj_ρ e g
      rw [FDRep.of_ρ'] at h1
      rw [h1]
      simp [LinearEquiv.conj_apply, L]⟩
  have hsurj : Function.Surjective (isotypicEval ρ U) := fun v =>
    ⟨Pi.single i₀ (L v ⊗ₜ f), by
      rw [isotypicEval_single, evalTensor_tmul]
      exact L.symm_apply_apply v⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj, hsurj⟩

/-- The evaluation map for every finite-dimensional representation of dimension `n` is
bijective. -/
theorem isotypicEval_bijective_aux (hdist : ∀ i j, Nonempty (U i ≅ U j) → i = j)
    (hcomplete : ∀ W : FDRep ℂ G, Simple W → ∃ i, Nonempty (W ≅ U i)) (n : ℕ) :
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), finrank ℂ V = n → Function.Bijective (isotypicEval ρ U) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ ρ hn
  rcases subsingleton_or_nontrivial V with hV | hV
  · have hsub : ∀ i, Subsingleton (HomRep ρ (U i)) := fun i =>
      ⟨fun f g => Representation.IntertwiningMap.ext
        (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩
    have hzero : ∀ x : Π i, U i ⊗[ℂ] HomRep ρ (U i), x = 0 := by
      intro x
      funext i
      have : (LinearMap.id : Module.End ℂ (HomRep ρ (U i))) = 0 :=
        LinearMap.ext fun _ => Subsingleton.elim _ _
      rw [Pi.zero_apply, ← LinearMap.id_apply (R := ℂ) (x i), ← LinearMap.lTensor_id, this,
        LinearMap.lTensor_zero, LinearMap.zero_apply]
    exact ⟨fun x y _ => (hzero x).trans (hzero y).symm,
      fun v => ⟨0, Subsingleton.elim _ _⟩⟩
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  by_cases hirr : ρ.IsIrreducible
  · exact isotypicEval_bijective_of_isIrreducible U hdist hcomplete hirr
  have hnt : Nontrivial (Subrepresentation ρ) :=
    ⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
  obtain ⟨a, ha⟩ : ∃ a : Subrepresentation ρ, a ≠ ⊥ ∧ a ≠ ⊤ := by
    by_contra! hc
    exact hirr ((isSimpleOrder_iff _).2 ⟨hnt, fun a => (em (a = ⊥)).imp id (hc a)⟩)
  obtain ⟨b, hab⟩ := exists_isCompl a
  have hlt : ∀ c : Subrepresentation ρ, c ≠ ⊤ → finrank ℂ c.toSubmodule < n := by
    intro c hc
    rw [← hn]
    exact Submodule.finrank_lt fun h => hc (Subrepresentation.toSubmodule_injective h)
  have hb : b ≠ ⊤ := fun h => ha.1 (by simpa [h] using hab.inf_eq_bot)
  have hab' := EnumerativeCombinatorics.Subrepresentation.isCompl_toSubmodule hab
  exact isotypicEval_bijective_of_add U (subrepIncl a) (subrepProj a b hab') (subrepIncl b)
    (subrepProj b a hab'.symm) (subrepIncl_subrepProj_add a b hab')
    (ih _ (hlt a ha.2) a.toRepresentation rfl) (ih _ (hlt b hb) b.toRepresentation rfl)

end

/-- The evaluation map is `G`-equivariant, `G` acting on the factors `U i`. -/
theorem isotypicEval_rTensor (g : G) (x : Π i, U i ⊗[ℂ] HomRep ρ (U i)) :
    isotypicEval ρ U (fun i => LinearMap.rTensor _ ((U i).ρ g) (x i)) =
      ρ g (isotypicEval ρ U x) := by
  simp only [isotypicEval_apply, map_sum, evalTensor_rTensor]

/-! ## The centralizer -/

/-- An element of the centralizer of `ρ`, as an intertwining map from `ρ` to itself. -/
def centralizerIntertwining (T : Subalgebra.centralizer ℂ (Set.range ρ)) :
    ρ.IntertwiningMap ρ :=
  ⟨T, fun g => ((Subalgebra.mem_centralizer_iff ℂ).1 T.2 (ρ g) ⟨g, rfl⟩).symm⟩

/-- For `T` in the centralizer of `ρ`, post-composition `f ↦ T ∘ f` on `Hom_G(W, V)`. -/
def postComp (T : Subalgebra.centralizer ℂ (Set.range ρ)) (W : FDRep ℂ G) :
    Module.End ℂ (HomRep ρ W) :=
  homComp (centralizerIntertwining ρ T) W

/-- Post-composition with `T` sends `f` to `w ↦ T (f w)`. -/
@[simp]
theorem postComp_apply (T : Subalgebra.centralizer ℂ (Set.range ρ)) (W : FDRep ℂ G)
    (f : HomRep ρ W) (w : W) : postComp ρ T W f w = (T : Module.End ℂ V) (f w) :=
  rfl

/-- The evaluation map intertwines `T` with `⊕ᵢ id ⊗ (T ∘ -)`. -/
theorem isotypicEval_postComp (T : Subalgebra.centralizer ℂ (Set.range ρ))
    (x : Π i, U i ⊗[ℂ] HomRep ρ (U i)) :
    isotypicEval ρ U (fun i => LinearMap.lTensor _ (postComp ρ T (U i)) (x i)) =
      (T : Module.End ℂ V) (isotypicEval ρ U x) :=
  isotypicEval_homComp U (centralizerIntertwining ρ T) x

omit [Fintype ι] in
/-- `T ↦ (T ∘ -)ᵢ` as an algebra homomorphism from the centralizer of `ρ`. -/
def centralizerAlgHom :
    Subalgebra.centralizer ℂ (Set.range ρ) →ₐ[ℂ] Π i, Module.End ℂ (HomRep ρ (U i)) where
  toFun T i := postComp ρ T (U i)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  commutes' c := by ext i f u; simp [Algebra.algebraMap_eq_smul_one]

/-! ## The isotypic decomposition -/

section Decomposition

variable [Finite G] [FiniteDimensional ℂ V] [∀ i, Simple (U i)]

variable {ρ U} in
/-- The evaluation map is bijective. -/
theorem isotypicEval_bijective (hdist : ∀ i j, Nonempty (U i ≅ U j) → i = j)
    (hcomplete : ∀ W : FDRep ℂ G, Simple W → ∃ i, Nonempty (W ≅ U i)) :
    Function.Bijective (isotypicEval ρ U) :=
  isotypicEval_bijective_aux U hdist hcomplete _ ρ rfl

/-- The isotypic decomposition `⊕ᵢ U i ⊗ Hom_G(U i, V) ≃ V`, `u ⊗ f ↦ f u`. -/
def isotypicEvalEquiv (hdist : ∀ i j, Nonempty (U i ≅ U j) → i = j)
    (hcomplete : ∀ W : FDRep ℂ G, Simple W → ∃ i, Nonempty (W ≅ U i)) :
    (Π i, U i ⊗[ℂ] HomRep ρ (U i)) ≃ₗ[ℂ] V :=
  LinearEquiv.ofBijective (isotypicEval ρ U) (isotypicEval_bijective hdist hcomplete)

/-- The isotypic decomposition agrees with the evaluation map. -/
theorem isotypicEvalEquiv_apply (hdist : ∀ i j, Nonempty (U i ≅ U j) → i = j)
    (hcomplete : ∀ W : FDRep ℂ G, Simple W → ∃ i, Nonempty (W ≅ U i))
    (x : Π i, U i ⊗[ℂ] HomRep ρ (U i)) :
    isotypicEvalEquiv ρ U hdist hcomplete x = isotypicEval ρ U x := rfl

/-- The isotypic decomposition is `G`-equivariant, `G` acting on the factors `U i`. -/
theorem isotypicEvalEquiv_rTensor (hdist : ∀ i j, Nonempty (U i ≅ U j) → i = j)
    (hcomplete : ∀ W : FDRep ℂ G, Simple W → ∃ i, Nonempty (W ≅ U i)) (g : G)
    (x : Π i, U i ⊗[ℂ] HomRep ρ (U i)) :
    isotypicEvalEquiv ρ U hdist hcomplete (fun i => LinearMap.rTensor _ ((U i).ρ g) (x i)) =
      ρ g (isotypicEvalEquiv ρ U hdist hcomplete x) :=
  isotypicEval_rTensor ρ U g x

/-- The isotypic decomposition intertwines `T` with `⊕ᵢ id ⊗ (T ∘ -)`. -/
theorem isotypicEvalEquiv_postComp (hdist : ∀ i j, Nonempty (U i ≅ U j) → i = j)
    (hcomplete : ∀ W : FDRep ℂ G, Simple W → ∃ i, Nonempty (W ≅ U i))
    (T : Subalgebra.centralizer ℂ (Set.range ρ))
    (x : Π i, U i ⊗[ℂ] HomRep ρ (U i)) :
    isotypicEvalEquiv ρ U hdist hcomplete
        (fun i => LinearMap.lTensor _ (postComp ρ T (U i)) (x i)) =
      (T : Module.End ℂ V) (isotypicEvalEquiv ρ U hdist hcomplete x) :=
  isotypicEval_postComp ρ U T x

omit [Fintype ι] in
/-- `T ↦ (T ∘ -)ᵢ` is bijective from the centralizer of `ρ` onto `Πᵢ End(Hom_G(U i, V))`. -/
theorem centralizerAlgHom_bijective [Finite ι] (hdist : ∀ i j, Nonempty (U i ≅ U j) → i = j)
    (hcomplete : ∀ W : FDRep ℂ G, Simple W → ∃ i, Nonempty (W ≅ U i)) :
    Function.Bijective (centralizerAlgHom ρ U) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let e := isotypicEvalEquiv ρ U hdist hcomplete
  refine ⟨fun S T hST => ?_, fun X => ?_⟩
  · refine Subtype.ext (LinearMap.ext fun v => ?_)
    obtain ⟨x, rfl⟩ := e.surjective v
    rw [isotypicEvalEquiv_apply, ← isotypicEval_postComp, ← isotypicEval_postComp]
    congr 1
    funext i
    rw [show postComp ρ S (U i) = postComp ρ T (U i) from congrFun hST i]
  · let L : (Π i, U i ⊗[ℂ] HomRep ρ (U i)) →ₗ[ℂ] (Π i, U i ⊗[ℂ] HomRep ρ (U i)) :=
      LinearMap.pi fun i => LinearMap.lTensor _ (X i) ∘ₗ LinearMap.proj i
    have hL : ∀ x i, L x i = LinearMap.lTensor _ (X i) (x i) := fun _ _ => rfl
    let T₀ : Module.End ℂ V := isotypicEval ρ U ∘ₗ L ∘ₗ e.symm.toLinearMap
    have hT₀ : ∀ x, T₀ (isotypicEval ρ U x) = isotypicEval ρ U (L x) := fun x => by
      simp only [T₀, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
      rw [show e.symm (isotypicEval ρ U x) = x from e.symm_apply_apply x]
    have hmem : T₀ ∈ Subalgebra.centralizer ℂ (Set.range ρ) := by
      rw [Subalgebra.mem_centralizer_iff]
      rintro _ ⟨g, rfl⟩
      refine LinearMap.ext fun v => ?_
      obtain ⟨x, rfl⟩ := e.surjective v
      rw [isotypicEvalEquiv_apply, Module.End.mul_apply, Module.End.mul_apply, hT₀,
        ← isotypicEval_rTensor, ← isotypicEval_rTensor, hT₀]
      congr 1
      funext i
      rw [hL, hL]
      change (LinearMap.rTensor _ ((U i).ρ g) ∘ₗ LinearMap.lTensor _ (X i)) (x i) =
        (LinearMap.lTensor _ (X i) ∘ₗ LinearMap.rTensor _ ((U i).ρ g)) (x i)
      rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
    refine ⟨⟨T₀, hmem⟩, funext fun i => LinearMap.ext fun f =>
      Representation.IntertwiningMap.ext (LinearMap.ext fun u => ?_)⟩
    change T₀ (f u) = X i f u
    have hfu : f u = isotypicEval ρ U (Pi.single i (u ⊗ₜ f)) := by
      rw [isotypicEval_single, evalTensor_tmul]
    rw [hfu, hT₀]
    have : L (Pi.single i (u ⊗ₜ f)) = Pi.single i (u ⊗ₜ X i f) := by
      funext j
      rw [hL]
      have h1 := Pi.apply_single (fun j => ⇑(LinearMap.lTensor (U j : Type) (X j)))
        (fun _ => map_zero _) i (u ⊗ₜ f) j
      rw [h1, LinearMap.lTensor_tmul]
    rw [this, isotypicEval_single, evalTensor_tmul]

/-- The centralizer of `ρ` is `Πᵢ End(Hom_G(U i, V))`, by `T ↦ (T ∘ -)ᵢ`. -/
def centralizerAlgEquiv (hdist : ∀ i j, Nonempty (U i ≅ U j) → i = j)
    (hcomplete : ∀ W : FDRep ℂ G, Simple W → ∃ i, Nonempty (W ≅ U i)) :
    Subalgebra.centralizer ℂ (Set.range ρ) ≃ₐ[ℂ] Π i, Module.End ℂ (HomRep ρ (U i)) :=
  AlgEquiv.ofBijective (centralizerAlgHom ρ U) (centralizerAlgHom_bijective ρ U hdist hcomplete)

/-- The `i`-th component of the image of `T` is post-composition `f ↦ T ∘ f` on `Hom_G(U i, V)`. -/
@[simp]
theorem centralizerAlgEquiv_apply (hdist : ∀ i j, Nonempty (U i ≅ U j) → i = j)
    (hcomplete : ∀ W : FDRep ℂ G, Simple W → ∃ i, Nonempty (W ≅ U i))
    (T : Subalgebra.centralizer ℂ (Set.range ρ)) (i : ι) :
    centralizerAlgEquiv ρ U hdist hcomplete T i = postComp ρ T (U i) := rfl

omit [Fintype ι] in
/-- The only subspaces of `Hom_G(U i, V)` stable under every `f ↦ T ∘ f`, `T` in the centralizer
of `ρ`, are `⊥` and `⊤`. -/
theorem eq_bot_or_eq_top_of_postComp_mem [Finite ι]
    (hdist : ∀ i j, Nonempty (U i ≅ U j) → i = j)
    (hcomplete : ∀ W : FDRep ℂ G, Simple W → ∃ i, Nonempty (W ≅ U i)) (i : ι)
    (p : Submodule ℂ (HomRep ρ (U i)))
    (hp : ∀ T : Subalgebra.centralizer ℂ (Set.range ρ), ∀ f ∈ p, postComp ρ T (U i) f ∈ p) :
    p = ⊥ ∨ p = ⊤ := by
  classical
  have hX : ∀ X : Module.End ℂ (HomRep ρ (U i)), ∀ f ∈ p, X f ∈ p := by
    intro X f hf
    obtain ⟨T, hT⟩ := (centralizerAlgHom_bijective ρ U hdist hcomplete).2
      (Pi.single (M := fun j => Module.End ℂ (HomRep ρ (U j))) i X)
    have : postComp ρ T (U i) = X := by
      rw [← Pi.single_eq_same (M := fun j => Module.End ℂ (HomRep ρ (U j))) i X, ← hT]
      rfl
    rw [← this]
    exact hp T f hf
  rcases eq_or_ne p ⊥ with h | h
  · exact Or.inl h
  refine Or.inr (eq_top_iff.2 fun g _ => ?_)
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ (HomRep ρ (U i)), φ f ≠ 0 := by
    by_contra! hc
    exact hf0 ((Module.forall_dual_apply_eq_zero_iff ℂ f).1 hc)
  have := hX ((φ f)⁻¹ • φ.smulRight g) f hf
  simpa [smul_smul, inv_mul_cancel₀ hφ] using this

end Decomposition

end

end

end EnumerativeCombinatorics
