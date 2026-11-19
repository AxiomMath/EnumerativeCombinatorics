/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.Character.HomogeneousComponent
public import EnumerativeCombinatorics.GLRepresentation.HomogeneousCompleteReducibility

/-!
# Complete reducibility of rational representations of `GL(n, ℂ)`

Theorem A2.4 (I) of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 442: a
rational representation of `GL(n, ℂ)` is completely reducible, and hence an internal direct sum of
finitely many irreducible subrepresentations.

Along the way:

* for a representation of any monoid, the subrepresentations of the restriction to a
  subrepresentation `W` are the subrepresentations of the whole contained in `W`;
* a representation that is the sum of completely reducible subrepresentations is completely
  reducible;
* a completely reducible finite-dimensional representation of any monoid is an internal direct
  sum of finitely many irreducible subrepresentations;
* the restriction of a polynomial (rational, homogeneous) representation of `GL(n, ℂ)` to a
  subrepresentation is polynomial (rational, homogeneous of the same degree);
* a nonzero homogeneous polynomial representation has nonnegative degree.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

/-! ## Subrepresentations and complete reducibility, for any monoid -/

section General

variable {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

/-- Two subrepresentations are complementary if and only if their underlying subspaces are. -/
theorem isCompl_iff_isCompl_toSubmodule {U U' : Subrepresentation ρ} :
    IsCompl U U' ↔ IsCompl U.toSubmodule U'.toSubmodule := by
  have hbot : (⊥ : Subrepresentation ρ).toSubmodule = ⊥ := rfl
  have htop : (⊤ : Subrepresentation ρ).toSubmodule = ⊤ := rfl
  rw [isCompl_iff, isCompl_iff, disjoint_iff, disjoint_iff, codisjoint_iff, codisjoint_iff,
    Subrepresentation.ext_iff, Subrepresentation.ext_iff, Subrepresentation.toSubmodule_inf,
    Subrepresentation.toSubmodule_sup, hbot, htop]

/-- The subrepresentations of the restriction of `ρ` to a subrepresentation `W` correspond to the
subrepresentations of `ρ` contained in `W`, by taking images in `V`. -/
def subrepresentationRestrictOrderIso (W : Subrepresentation ρ) :
    Subrepresentation W.toRepresentation ≃o Set.Iic W where
  toFun S := ⟨⟨S.toSubmodule.map W.toSubmodule.subtype, by
      rintro g _ ⟨x, hx, rfl⟩
      exact ⟨W.toRepresentation g x, S.apply_mem_toSubmodule g hx, rfl⟩⟩, by
      rintro _ ⟨x, -, rfl⟩
      exact x.2⟩
  invFun T := ⟨T.1.toSubmodule.comap W.toSubmodule.subtype,
    fun g x hx => T.1.apply_mem_toSubmodule g hx⟩
  left_inv S := by
    ext x
    change (x : V) ∈ S.toSubmodule.map W.toSubmodule.subtype ↔ x ∈ S.toSubmodule
    simp
  right_inv T := by
    ext x
    change x ∈ (T.1.toSubmodule.comap W.toSubmodule.subtype).map W.toSubmodule.subtype ↔
      x ∈ T.1.toSubmodule
    rw [Submodule.map_comap_subtype]
    exact ⟨fun h => h.2, fun h => ⟨T.2 h, h⟩⟩
  map_rel_iff' {S T} := by
    change S.toSubmodule.map W.toSubmodule.subtype ≤ T.toSubmodule.map W.toSubmodule.subtype ↔
      S.toSubmodule ≤ T.toSubmodule
    exact Submodule.map_le_map_iff_of_injective W.toSubmodule.injective_subtype _ _

/-- The sum, as a subspace, of a family of subrepresentations is invariant. -/
theorem apply_mem_iSup_toSubmodule {ι : Sort*} (W : ι → Subrepresentation ρ) (g : G) {v : V}
    (hv : v ∈ ⨆ i, (W i).toSubmodule) : ρ g v ∈ ⨆ i, (W i).toSubmodule := by
  have h : (⨆ i, (W i).toSubmodule).map (ρ g) ≤ ⨆ i, (W i).toSubmodule := by
    rw [Submodule.map_iSup]
    exact iSup_mono fun i => Submodule.map_le_iff_le_comap.2
      fun x hx => (W i).apply_mem_toSubmodule g hx
  exact h ⟨v, hv, rfl⟩

/-- The subrepresentation spanned by a family of subrepresentations: its underlying subspace is
the sum of theirs. -/
def iSupSubrep {ι : Sort*} (W : ι → Subrepresentation ρ) : Subrepresentation ρ :=
  ⟨⨆ i, (W i).toSubmodule, fun g _ hv => apply_mem_iSup_toSubmodule W g hv⟩

/-- The underlying subspace of `iSupSubrep W` is `⨆ i, (W i).toSubmodule`. -/
@[simp]
theorem toSubmodule_iSupSubrep {ι : Sort*} (W : ι → Subrepresentation ρ) :
    (iSupSubrep W).toSubmodule = ⨆ i, (W i).toSubmodule :=
  rfl

/-- A representation that is the sum of a family of completely reducible subrepresentations is
completely reducible. -/
theorem isCompletelyReducible_of_iSup_eq_top {ι : Type*} (W : ι → Subrepresentation ρ)
    (hW : ⨆ i, (W i).toSubmodule = ⊤) (h : ∀ i, IsCompletelyReducible (W i).toRepresentation) :
    IsCompletelyReducible ρ := by
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  rw [isCompletelyReducible_iff_complementedLattice, e.complementedLattice_iff]
  have hss : ∀ i, IsSemisimpleModule (MonoidAlgebra ℂ G) (e (W i)) := fun i =>
    (isSemisimpleModule_iff _ _).mpr ((Submodule.mapIic _).complementedLattice_iff.mpr
      ((e.Iic (W i)).complementedLattice_iff.mp
        ((subrepresentationRestrictOrderIso (W i)).complementedLattice_iff.mp
          ((isCompletelyReducible_iff_complementedLattice _).mp (h i)))))
  have htop : ⨆ i, e (W i) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : (show V from x) ∈ ⨆ i, (W i).toSubmodule := hW ▸ Submodule.mem_top
    exact Submodule.iSup_induction (fun i => (W i).toSubmodule)
      (motive := fun y : V => (show ρ.asModule from y) ∈ ⨆ i, e (W i)) hx
      (fun i _ hy => le_iSup (fun i => e (W i)) i hy) (Submodule.zero_mem _)
      fun _ _ => Submodule.add_mem _
  exact (isSemisimpleModule_iff _ _).mp
    (isSemisimpleModule_of_isSemisimpleModule_submodule' hss htop)

/-- The restriction of `ρ` to a subrepresentation `W` is irreducible if and only if `W` is a
minimal nonzero subrepresentation. -/
theorem isIrreducible_toRepresentation_iff_isAtom (W : Subrepresentation ρ) :
    W.toRepresentation.IsIrreducible ↔ IsAtom W := by
  change IsSimpleOrder _ ↔ _
  rw [(subrepresentationRestrictOrderIso W).isSimpleOrder_iff, Set.isSimpleOrder_Iic_iff_isAtom]

/-- A completely reducible finite-dimensional representation is an internal direct sum of
finitely many irreducible subrepresentations. -/
theorem exists_isInternal_of_isCompletelyReducible [FiniteDimensional ℂ V]
    (h : IsCompletelyReducible ρ) :
    ∃ (k : ℕ) (U : Fin k → Subrepresentation ρ),
      (∀ i, (U i).toRepresentation.IsIrreducible) ∧
        DirectSum.IsInternal fun i => (U i).toSubmodule := by
  classical
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  have : IsSemisimpleModule (MonoidAlgebra ℂ G) ρ.asModule :=
    (isSemisimpleModule_iff _ _).mpr (e.complementedLattice_iff.mp
      ((isCompletelyReducible_iff_complementedLattice _).mp h))
  obtain ⟨s, hind, htop, hsimple⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top (MonoidAlgebra ℂ G) ρ.asModule
  let p : s → Subrepresentation ρ := fun m => e.symm m.1
  have hep : ∀ m : s, e (p m) = m.1 := fun m => e.apply_symm_apply m.1
  have hatom : ∀ m : s, IsAtom (p m) := fun m => by
    rw [← e.isAtom_iff, hep]
    exact isSimpleModule_iff_isAtom.mp (hsimple m.1 m.2)
  have hind' : iSupIndep fun m : s => (p m).toSubmodule := by
    intro m
    have hle : (⨆ (j : s) (_ : j ≠ m), (p j).toSubmodule) ≤
        (e.symm (sSup (s \ {m.1}))).toSubmodule := by
      refine iSup₂_le fun j hj => ?_
      change p j ≤ e.symm (sSup (s \ {m.1}))
      rw [← e.le_iff_le, hep, e.apply_symm_apply]
      exact le_sSup ⟨j.2, fun hjm => hj (Subtype.ext hjm)⟩
    exact Submodule.disjoint_def.mpr fun x hx hx' =>
      Submodule.disjoint_def.mp (hind m.2) x hx (hle hx')
  have hsup : ⨆ m : s, (p m).toSubmodule = ⊤ := by
    have h1 : e (iSupSubrep p) = ⊤ := by
      rw [eq_top_iff, ← htop]
      refine sSup_le fun m hm => ?_
      calc m = e (p ⟨m, hm⟩) := (hep ⟨m, hm⟩).symm
        _ ≤ e (iSupSubrep p) :=
          e.le_iff_le.mpr (le_iSup (fun j => (p j).toSubmodule) ⟨m, hm⟩)
    have h2 : iSupSubrep p = ⊤ := by
      rw [← e.symm_apply_apply (iSupSubrep p), h1, map_top]
    exact congrArg Subrepresentation.toSubmodule h2
  have hne : ∀ m : s, (p m).toSubmodule ≠ ⊥ := fun m hm =>
    (hatom m).1 (Subrepresentation.ext hm)
  have hfin : Finite s := by
    have := hind'.fintypeNeBotOfFiniteDimensional
    exact Finite.of_equiv _ (Equiv.subtypeUnivEquiv hne)
  obtain ⟨k, ⟨f⟩⟩ := Finite.exists_equiv_fin s
  refine ⟨k, fun i => p (f.symm i), fun i =>
    (isIrreducible_toRepresentation_iff_isAtom _).mpr (hatom _), ?_⟩
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨hind'.comp f.symm.injective, ?_⟩
  rw [← hsup]
  exact f.symm.iSup_comp (g := fun m => (p m).toSubmodule)

/-- A representation on a zero space is completely reducible. -/
theorem isCompletelyReducible_of_subsingleton [Subsingleton V] : IsCompletelyReducible ρ := by
  intro U
  refine ⟨⊤, isCompl_iff_isCompl_toSubmodule.mpr ?_⟩
  rw [Submodule.eq_bot_of_subsingleton (p := U.toSubmodule)]
  exact isCompl_bot_top

end General

/-! ## Restrictions of representations of `GL(n, ℂ)` -/

section GLRep

variable {n : ℕ} {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

/-- If an injective linear map `j : V' → V` intertwines `ρ'` with a polynomial representation
`ρ`, then `ρ'` is polynomial. -/
theorem isPolynomialRep_of_injective {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    {ρ' : Representation ℂ (GL (Fin n) ℂ) V'} (hρ : IsPolynomialRep ρ) (j : V' →ₗ[ℂ] V)
    (hj : Function.Injective j) (hjρ : ∀ g v, j (ρ' g v) = ρ g (j v)) :
    IsPolynomialRep ρ' := by
  obtain ⟨r, hr⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  intro v f
  obtain ⟨p, hp⟩ := hρ (j v) (f ∘ₗ r)
  refine ⟨p, fun g => ?_⟩
  rw [← hp g, LinearMap.comp_apply, ← hjρ, ← LinearMap.comp_apply r j, hr, LinearMap.id_apply]

/-- If an injective linear map `j : V' → V` intertwines `ρ'` with a rational representation `ρ`,
then `ρ'` is rational. -/
theorem isRationalRep_of_injective {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    {ρ' : Representation ℂ (GL (Fin n) ℂ) V'} (hρ : IsRationalRep ρ) (j : V' →ₗ[ℂ] V)
    (hj : Function.Injective j) (hjρ : ∀ g v, j (ρ' g v) = ρ g (j v)) :
    IsRationalRep ρ' := by
  obtain ⟨r, hr⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  intro v f
  obtain ⟨p, q, hpq⟩ := hρ (j v) (f ∘ₗ r)
  refine ⟨p, q, fun g => ⟨(hpq g).1, ?_⟩⟩
  rw [← (hpq g).2, LinearMap.comp_apply, ← hjρ, ← LinearMap.comp_apply r j, hr,
    LinearMap.id_apply]

/-- The restriction of a polynomial representation of `GL(n, ℂ)` to a subrepresentation is
polynomial. -/
theorem isPolynomialRep_toRepresentation {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    (hρ : IsPolynomialRep ρ) (W : Subrepresentation ρ) : IsPolynomialRep W.toRepresentation :=
  isPolynomialRep_of_injective hρ W.toSubmodule.subtype W.toSubmodule.injective_subtype
    fun _ _ => rfl

/-- The restriction of a rational representation of `GL(n, ℂ)` to a subrepresentation is
rational. -/
theorem isRationalRep_toRepresentation {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    (hρ : IsRationalRep ρ) (W : Subrepresentation ρ) : IsRationalRep W.toRepresentation :=
  isRationalRep_of_injective hρ W.toSubmodule.subtype W.toSubmodule.injective_subtype
    fun _ _ => rfl

/-- The restriction of a representation of `GL(n, ℂ)`, homogeneous of degree `m`, to a
subrepresentation is homogeneous of degree `m`. -/
theorem isHomogeneousRep_toRepresentation {ρ : Representation ℂ (GL (Fin n) ℂ) V} {m : ℤ}
    (hρ : IsHomogeneousRep ρ m) (W : Subrepresentation ρ) :
    IsHomogeneousRep W.toRepresentation m := by
  intro α g
  refine LinearMap.ext fun v => Subtype.ext ?_
  change ρ (scalarGL α * g) v = ((α ^ m : ℂˣ) : ℂ) • ρ g v
  rw [hρ]
  rfl

/-- The determinant of the scalar matrix `αI` is `α^n`. -/
theorem det_scalarGL (α : ℂˣ) : Matrix.GeneralLinearGroup.det (scalarGL (n := n) α) = α ^ n := by
  ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, Units.val_pow_eq_pow_val]
  change (Matrix.scalar (Fin n) (α : ℂ)).det = _
  rw [Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- The underlying subspace of `homogeneousSubrep ρ k` is `homogeneousComponentRep ρ k`. -/
@[simp]
theorem toSubmodule_homogeneousSubrep (ρ : Representation ℂ (GL (Fin n) ℂ) V) (k : ℤ) :
    (homogeneousSubrep ρ k).toSubmodule = homogeneousComponentRep ρ k :=
  rfl

/-- If the determinant twist `det^m ⊗ φ` is completely reducible, then so is `φ`. -/
theorem isCompletelyReducible_of_detTwist {ρ : Representation ℂ (GL (Fin n) ℂ) V} {m : ℤ}
    (h : IsCompletelyReducible (detTwist ρ m)) : IsCompletelyReducible ρ := by
  intro U
  let U₁ : Subrepresentation (detTwist ρ m) :=
    ⟨U.toSubmodule, fun g v hv => U.toSubmodule.smul_mem _ (U.apply_mem_toSubmodule g hv)⟩
  obtain ⟨U₁', hU⟩ := h U₁
  refine ⟨⟨U₁'.toSubmodule, fun g v hv => ?_⟩, ?_⟩
  · have h1 := U₁'.apply_mem_toSubmodule g hv
    change ((Matrix.GeneralLinearGroup.det g ^ m : ℂˣ) : ℂ) • ρ g v ∈ U₁'.toSubmodule at h1
    rwa [← Units.smul_def, Submodule.smul_mem_iff'] at h1
  · exact isCompl_iff_isCompl_toSubmodule.mpr
      ((isCompl_iff_isCompl_toSubmodule (U := U₁) (U' := U₁')).mp hU)

/-- A nonzero polynomial representation of `GL(n, ℂ)`, homogeneous of degree `d ∈ ℤ`, has
`d ≥ 0`. -/
theorem nonneg_of_isPolynomialRep_of_isHomogeneousRep [Nontrivial V]
    {ψ : Representation ℂ (GL (Fin n) ℂ) V} {d : ℤ} (hψ : IsPolynomialRep ψ)
    (hd : IsHomogeneousRep ψ d) : 0 ≤ d := by
  by_contra! hneg
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℂ V, f v ≠ 0 := by
    by_contra! H
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ v).mp H)
  obtain ⟨p, hp⟩ := hψ v f
  have hscal : ∀ α : ℂˣ,
      MvPolynomial.eval (glEntries (scalarGL α)) p = ((α ^ d : ℂˣ) : ℂ) * f v := by
    intro α
    rw [← hp, ← mul_one (scalarGL α), hd, map_one, LinearMap.smul_apply, map_smul,
      Module.End.one_apply, smul_eq_mul]
  let x : Fin n × Fin n → Polynomial ℂ := fun ij => if ij.1 = ij.2 then Polynomial.X else 0
  let pbar : Polynomial ℂ := MvPolynomial.aeval x p
  have heval : ∀ α : ℂˣ, pbar.eval (α : ℂ) = ((α ^ d : ℂˣ) : ℂ) * f v := by
    intro α
    rw [← hscal, ← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
    change MvPolynomial.eval _ p = _
    have hx : (fun ij => Polynomial.aeval (α : ℂ) (x ij)) = glEntries (scalarGL α) := by
      funext ij
      by_cases h : ij.1 = ij.2 <;> simp [x, h, glEntries, scalarGL, Matrix.scalar_apply]
    rw [hx]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = -d := ⟨(-d).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hm0 : m ≠ 0 := by omega
  let Q : Polynomial ℂ := Polynomial.X ^ m * pbar - Polynomial.C (f v)
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := {z : ℂ | z ≠ 0}) (fun z hz => ?_)
      (Set.finite_singleton (0 : ℂ)).infinite_compl
    have h1 := heval (Units.mk0 z hz)
    simp only [Units.val_mk0, Units.val_zpow_eq_zpow_val] at h1
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Q, h1, ← mul_assoc,
      ← zpow_natCast, ← zpow_add₀ hz, hm, neg_add_cancel, zpow_zero, one_mul, sub_self]
  exact hf (by simpa [Q, hm0] using (congrArg (Polynomial.eval 0) hQ).symm)

/-! ## Theorem A2.4 (I) -/

/-- Theorem A2.4 (I), first half: a rational representation of `GL(n, ℂ)` is completely
reducible. -/
theorem isCompletelyReducible_of_isRationalRep [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} (hρ : IsRationalRep ρ) : IsCompletelyReducible ρ := by
  obtain ⟨N, hN⟩ := exists_isPolynomialRep_detTwist_of_isRationalRep hρ
  refine isCompletelyReducible_of_iSup_eq_top (homogeneousSubrep ρ)
    (isInternal_homogeneousComponentRep hρ).submodule_iSup_eq_top
    fun k => ?_
  apply isCompletelyReducible_of_detTwist (m := N)
  rcases subsingleton_or_nontrivial (homogeneousSubrep ρ k).toSubmodule with hs | hs
  · exact isCompletelyReducible_of_subsingleton
  have hpol : IsPolynomialRep (detTwist (homogeneousSubrep ρ k).toRepresentation N) :=
    isPolynomialRep_of_injective hN (Submodule.subtype _) (Submodule.injective_subtype _)
      fun _ _ => rfl
  have hhom : IsHomogeneousRep (detTwist (homogeneousSubrep ρ k).toRepresentation N)
      (k + (n : ℤ) * N) := by
    intro α g
    refine LinearMap.ext fun v => Subtype.ext ?_
    change ((Matrix.GeneralLinearGroup.det (scalarGL α * g) ^ (N : ℤ) : ℂˣ) : ℂ) •
        ρ (scalarGL α * g) v =
      ((α ^ (k + (n : ℤ) * N) : ℂˣ) : ℂ) •
        ((Matrix.GeneralLinearGroup.det g ^ (N : ℤ) : ℂˣ) : ℂ) • ρ g v
    have hgv := mem_homogeneousComponentRep_iff.mp
      ((homogeneousSubrep ρ k).apply_mem_toSubmodule g v.2) α
    rw [map_mul ρ, Module.End.mul_apply, hgv, map_mul, det_scalarGL, smul_smul, smul_smul]
    congr 1
    rw [mul_zpow, zpow_add, ← zpow_natCast, ← zpow_mul, mul_comm (n : ℤ)]
    push_cast
    ring
  obtain ⟨d, hd⟩ :=
    Int.eq_ofNat_of_zero_le (nonneg_of_isPolynomialRep_of_isHomogeneousRep hpol hhom)
  rw [hd] at hhom
  exact isCompletelyReducible_of_isPolynomialRep_of_isHomogeneousRep hpol hhom

/-- **Theorem A2.4 (I)** (p. 442): every rational representation `φ` of `GL(n, ℂ)` is completely
reducible (every invariant subspace has an invariant complement); hence `φ` is a direct sum of
irreducible representations: there are finitely many irreducible subrepresentations `U_1, …, U_k`
with `W = U_1 ⊕ ⋯ ⊕ U_k` (an internal direct sum). -/
@[enumerative_combinatorics "thm_7A2_4a"]
theorem isCompletelyReducible_and_exists_isInternal_of_isRationalRep
    [FiniteDimensional ℂ V] {ρ : Representation ℂ (GL (Fin n) ℂ) V} (hρ : IsRationalRep ρ) :
    IsCompletelyReducible ρ ∧
      ∃ (k : ℕ) (U : Fin k → Subrepresentation ρ),
        (∀ i, (U i).toRepresentation.IsIrreducible) ∧
          DirectSum.IsInternal fun i => (U i).toSubmodule :=
  ⟨isCompletelyReducible_of_isRationalRep hρ,
    exists_isInternal_of_isCompletelyReducible (isCompletelyReducible_of_isRationalRep hρ)⟩

end GLRep

end

end EnumerativeCombinatorics
