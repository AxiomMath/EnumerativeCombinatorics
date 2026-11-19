/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.FiniteFieldMatrix.OrbitType
public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# The cycle indicator of `Mat(n, q)` (Section 1.10.1)

The cycle indicator `Z_n(t; q)` of `Mat(n, q)`, the centralizer counts `c_f(λ)` (and their
product formula over the orbit type), the generating function of Theorem 1.10.4 and the
centralizer count of Lemma 1.10.5 (Stanley, *Enumerative Combinatorics* Vol. 1, Section 1.10,
pp. 92-95). The later consequences 1.10.6-1.10.11 are in
`EnumerativeCombinatorics.FiniteFieldMatrix.Diagonalizable` and
`EnumerativeCombinatorics.FiniteFieldMatrix.CentralizerCount`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

variable (F : Type*) [Field F] [Fintype F]

/-- Conjugation by `e` identifies the automorphisms of isomorphic modules. -/
private def linearEquivAutCongr {R V W : Type*} [Semiring R] [AddCommMonoid V] [AddCommMonoid W]
    [Module R V] [Module R W] (e : V ≃ₗ[R] W) : (V ≃ₗ[R] V) ≃ (W ≃ₗ[R] W) where
  toFun a := e.symm.trans (a.trans e)
  invFun b := e.trans (b.trans e.symm)
  left_inv a := by ext; simp
  right_inv b := by ext; simp

/-- If there are no nonzero maps between distinct factors, the automorphisms of a finite product
are the products of automorphisms of the factors. -/
private noncomputable def piLinearEquivAutEquiv {R ι : Type*} [CommRing R] [Finite ι]
    [DecidableEq ι]
    {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (h : ∀ i j, i ≠ j → ∀ g : N i →ₗ[R] N j, g = 0) :
    (Π i, N i ≃ₗ[R] N i) ≃ ((Π i, N i) ≃ₗ[R] (Π i, N i)) := by
  refine Equiv.ofBijective LinearEquiv.piCongrRight ⟨?_, ?_⟩
  · intro e e' hee
    funext i
    ext x
    simpa using congrArg (fun E : (Π i, N i) ≃ₗ[R] (Π i, N i) => E (Pi.single i x) i) hee
  · intro E
    have key : ∀ (E : (Π i, N i) ≃ₗ[R] (Π i, N i)) (i : ι) (x : N i),
        E (Pi.single i x) = Pi.single i (E (Pi.single i x) i) := by
      intro E i x
      funext j
      by_cases hji : j = i
      · subst hji
        simp
      · rw [Pi.single_eq_of_ne hji]
        have := h i j (Ne.symm hji)
          ((LinearMap.proj j).comp (E.toLinearMap.comp (LinearMap.single R N i)))
        exact LinearMap.congr_fun this x
    let a : ∀ i, N i →ₗ[R] N i := fun i =>
      (LinearMap.proj i).comp (E.toLinearMap.comp (LinearMap.single R N i))
    let b : ∀ i, N i →ₗ[R] N i := fun i =>
      (LinearMap.proj i).comp (E.symm.toLinearMap.comp (LinearMap.single R N i))
    have ha : ∀ i x, a i x = E (Pi.single i x) i := fun i x => rfl
    have hb : ∀ i x, b i x = E.symm (Pi.single i x) i := fun i x => rfl
    refine ⟨fun i => LinearEquiv.ofLinearMap (a i) (b i) ?_ ?_, ?_⟩
    · ext x
      simp only [LinearMap.coe_comp, Function.comp_apply, ha, hb, LinearMap.id_coe, id_eq]
      rw [← key E.symm i x]
      simp
    · ext x
      simp only [LinearMap.coe_comp, Function.comp_apply, ha, hb, LinearMap.id_coe, id_eq]
      rw [← key E i x]
      simp
    · apply LinearEquiv.toLinearMap_injective
      apply LinearMap.pi_ext
      intro i x
      simp only [LinearEquiv.coe_coe]
      rw [key E i x]
      funext j
      by_cases hji : j = i
      · subst hji
        simp [ha]
      · simp [Pi.single_eq_of_ne hji]

/-- An endomorphism commuting with `b` commutes with every polynomial in `b`. -/
theorem commute_aeval_of_commute {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {a b : Module.End R M} (h : Commute a b) (p : R[X]) : Commute a (aeval b p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add_right hq
  | monomial n c =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_right c a).mul_right (h.pow_right n)

/-- Linear automorphisms commuting with `φ` are the `R[X]`-automorphisms of `AEval' φ`. -/
private noncomputable def commuteLinearEquivEquiv {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M]
    (φ : Module.End R M) :
    {e : M ≃ₗ[R] M // (e : Module.End R M) * φ = φ * e} ≃
      (Module.AEval' φ ≃ₗ[R[X]] Module.AEval' φ) where
  toFun e :=
    { toFun := fun x => Module.AEval'.of φ (e.1 ((Module.AEval'.of φ).symm x))
      invFun := fun x => Module.AEval'.of φ (e.1.symm ((Module.AEval'.of φ).symm x))
      map_add' := by intro x y; simp
      map_smul' := by
        intro p x
        have hc := commute_aeval_of_commute (a := (e.1 : Module.End R M)) (b := φ) e.2 p
        apply (Module.AEval'.of φ).symm.injective
        simp only [Module.AEval.of_symm_smul, RingHom.id_apply, LinearEquiv.symm_apply_apply]
        exact LinearMap.congr_fun hc _
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  invFun E :=
    ⟨(Module.AEval'.of φ).trans ((E.restrictScalars R).trans (Module.AEval'.of φ).symm),
    by
      ext m
      simp only [Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        LinearEquiv.restrictScalars_apply]
      rw [← Module.AEval'.X_smul_of, E.map_smul, Module.AEval'.of_symm_X_smul]⟩
  left_inv e := by ext; simp
  right_inv E := by ext; simp

/-- Invertible matrices commuting with `M` are the linear automorphisms commuting with `M`. -/
private noncomputable def centralizerGLEquiv {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) :
    {A : GL (Fin n) K // (A : Matrix (Fin n) (Fin n) K) * M = M * A} ≃
      {e : (Fin n → K) ≃ₗ[K] (Fin n → K) //
        (e : Module.End K (Fin n → K)) * Matrix.toLin' M = Matrix.toLin' M * e} :=
  (Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin n → K))).toEquiv.subtypeEquiv (by
    intro A
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulEquiv.trans_apply,
      LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap,
      Matrix.GeneralLinearGroup.coe_toLin]
    rw [← Matrix.toLin'_apply', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
    exact Matrix.toLin'.injective.eq_iff.symm)

/-- A linear map from a module killed by `a` to one killed by `b`, with `a`, `b` coprime, is
zero. -/
theorem linearMap_eq_zero_of_isCoprime {R A B : Type*} [CommRing R] [AddCommGroup A]
    [AddCommGroup B] [Module R A] [Module R B] {a b : R} (hab : IsCoprime a b)
    (ha : ∀ x : A, a • x = 0) (hb : ∀ y : B, b • y = 0) (φ : A →ₗ[R] B) : φ = 0 := by
  ext x
  obtain ⟨u, v, huv⟩ := hab
  have : φ x = (u * a + v * b) • φ x := by rw [huv, one_smul]
  rw [this, add_smul, mul_smul, mul_smul, ← φ.map_smul, ha, hb, φ.map_zero, smul_zero,
    smul_zero, add_zero, LinearMap.zero_apply]

private theorem pow_smul_pi_quotient_eq_zero {R : Type*} [CommRing R] {m : ℕ} (f : R)
    (e : Fin m → ℕ)
    (x : Π i : Fin m, R ⧸ Ideal.span {f ^ e i}) : f ^ (∑ i, e i) • x = 0 := by
  funext i
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x i)
  rw [Pi.smul_apply, ← hp, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
    Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact Dvd.dvd.mul_right (pow_dvd_pow _ (Finset.single_le_sum (by simp) (Finset.mem_univ i))) _

/-- Distinct monic irreducible polynomials are coprime. -/
theorem MonicIrreducible.isCoprime_of_ne {K : Type*} [Field K] {f g : MonicIrreducible K}
    (hfg : f ≠ g) :
    IsCoprime (f : K[X]) g := by
  refine (Irreducible.coprime_iff_not_dvd f.2.2).2 fun hdvd => hfg (Subtype.ext ?_)
  exact eq_of_monic_of_associated f.2.1 g.2.1 (Irreducible.associated_of_dvd f.2.2 g.2.2 hdvd)

/-- Restriction of a product to a finite set outside of which the factors are trivial. -/
private noncomputable def piRestrictLinearEquiv {R ι : Type*} [Semiring R] {N : ι → Type*}
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] (S : Finset ι)
    (hS : ∀ i ∉ S, Subsingleton (N i)) : (Π i, N i) ≃ₗ[R] Π i : S, N i := by
  classical
  exact
  { toFun := fun x i => x i.1
    invFun := fun y i => if h : i ∈ S then y ⟨i, h⟩ else 0
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := by
      intro x; funext i
      by_cases h : i ∈ S
      · simp [h]
      · exact (hS i h).elim _ _
    right_inv := by
      intro y; funext i
      simp }

/-- A direct sum of nonzero modules that is finite has a finite index type. -/
private theorem finite_of_linearEquiv_directSum {R V ι : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] [Finite V] {Q : ι → Type*} [∀ i, AddCommMonoid (Q i)] [∀ i, Module R (Q i)]
    [∀ i, Nontrivial (Q i)] (e : V ≃ₗ[R] DirectSum ι Q) : Finite ι := by
  classical
  have : Finite (DirectSum ι Q) := Finite.of_equiv V e.toEquiv
  choose x hx using fun i => exists_ne (0 : Q i)
  refine Finite.of_injective (fun i => DirectSum.of Q i (x i)) ?_
  intro i j hij
  by_contra hne
  have := congrArg (fun y : DirectSum ι Q => y i) hij
  simp only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hne] at this
  exact hx i this

/-- `K[X] ⧸ (f ^ k)` is nontrivial for a monic irreducible `f` and `0 < k`. -/
theorem nontrivial_quotient_span_pow {K : Type*} [Field K] (f : MonicIrreducible K) {k : ℕ}
    (hk : 0 < k) : Nontrivial (K[X] ⧸ Ideal.span {(f : K[X]) ^ k}) := by
  refine Submodule.Quotient.nontrivial_iff.mpr ?_
  rw [Ne, Ideal.span_singleton_eq_top, isUnit_pow_iff hk.ne']
  exact f.2.2.not_isUnit

omit [Fintype F] in
/-- `c_G(M) = ∏_{f ∈ I} c_f(Φ_M(f))`: the number of `A ∈ GL(n, q)` commuting with `M`. -/
@[enumerative_combinatorics "lem_1_10_p94_centralizer_prod"]
theorem card_centralizer_eq_finprod [Finite F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    Nat.card {A : GL (Fin n) F // (A : Matrix (Fin n) (Fin n) F) * M = M * A} =
      ∏ᶠ f : MonicIrreducible F, centralizerCount F f (orbitType M f) := by
  classical
  obtain ⟨e⟩ := orbitType_moduleDecomposition M
  have hQ : ∀ p : (Σ f : MonicIrreducible F, Fin (orbitType M f).2.parts.toList.length),
      Nontrivial
        (F[X] ⧸ Ideal.span {(p.1 : F[X]) ^ (orbitType M p.1).2.parts.toList.get p.2}) :=
    fun p => nontrivial_quotient_span_pow p.1
      ((orbitType M p.1).2.parts_pos (Multiset.mem_toList.mp (List.get_mem _ _)))
  have : Finite (Module.AEval' (Matrix.toLin' M)) :=
    Finite.of_equiv _ (Module.AEval'.of (Matrix.toLin' M)).toEquiv
  have hσ := finite_of_linearEquiv_directSum e
  let _ : Fintype (Σ f : MonicIrreducible F, Fin (orbitType M f).2.parts.toList.length) :=
    Fintype.ofFinite _
  let S : Finset (MonicIrreducible F) :=
    (Finset.univ :
      Finset (Σ f : MonicIrreducible F, Fin (orbitType M f).2.parts.toList.length)).image
        Sigma.fst
  have hS : ∀ f ∉ S, (orbitType M f).2.parts.toList.length = 0 := by
    intro f hf
    by_contra h
    exact hf (Finset.mem_image.mpr
      ⟨⟨f, ⟨0, Nat.pos_of_ne_zero h⟩⟩, Finset.mem_univ _, rfl⟩)
  let N : MonicIrreducible F → Type _ := fun f =>
    Π i : Fin (orbitType M f).2.parts.toList.length,
      F[X] ⧸ Ideal.span {(f : F[X]) ^ (orbitType M f).2.parts.toList.get i}
  have hsub : ∀ f ∉ S, Subsingleton (N f) := by
    intro f hf
    refine ⟨fun x y => funext fun i => ?_⟩
    have := hS f hf
    exact absurd i.2 (by omega)
  let E : Module.AEval' (Matrix.toLin' M) ≃ₗ[F[X]] Π f : S, N f :=
    e ≪≫ₗ DirectSum.linearEquivFunOnFintype F[X] _ _ ≪≫ₗ
      LinearEquiv.piCurry F[X] (fun (f : MonicIrreducible F)
        (i : Fin (orbitType M f).2.parts.toList.length) =>
          F[X] ⧸ Ideal.span {(f : F[X]) ^ (orbitType M f).2.parts.toList.get i}) ≪≫ₗ
      piRestrictLinearEquiv S hsub
  have hhom : ∀ i j : S, i ≠ j → ∀ g : N i →ₗ[F[X]] N j, g = 0 := fun i j hij g =>
    linearMap_eq_zero_of_isCoprime
      ((MonicIrreducible.isCoprime_of_ne fun h => hij (Subtype.ext h)).pow)
      (pow_smul_pi_quotient_eq_zero _ _) (pow_smul_pi_quotient_eq_zero _ _) g
  rw [Nat.card_congr ((centralizerGLEquiv M).trans
      ((commuteLinearEquivEquiv _).trans (linearEquivAutCongr E))),
    ← Nat.card_congr (piLinearEquivAutEquiv (N := fun f : S => N f) hhom), Nat.card_pi,
    finprod_eq_prod_of_mulSupport_subset _ (s := S)]
  · exact Finset.prod_coe_sort S (fun f => centralizerCount F f (orbitType M f))
  · intro f hf
    by_contra hfS
    have := hsub f hfS
    exact hf Nat.card_unique

omit [Fintype F] in
/-- The book's definition of `c_f(λ)`: for a matrix `M` with `Φ_M(f) = λ` and `Φ_M(g) = ∅` for
`g ≠ f`, the number of `A ∈ GL(n, q)` commuting with `M` is `c_f(λ)`. -/
@[enumerative_combinatorics "lem_1_10_p93_centralizer_count_single"]
theorem card_centralizer_eq_centralizerCount [Finite F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F)
    (f : MonicIrreducible F) (l : Par) (hf : orbitType M f = l)
    (hg : ∀ g, g ≠ f → (orbitType M g).1 = 0) :
    Nat.card {A : GL (Fin n) F // (A : Matrix (Fin n) (Fin n) F) * M = M * A} =
      centralizerCount F f l := by
  rw [card_centralizer_eq_finprod F M, finprod_eq_single _ f, hf]
  intro g hg'
  have h0 := parts_eq_zero_of_fst_eq_zero (hg g hg')
  have hl : (orbitType M g).2.parts.toList.length = 0 := by simp [h0]
  have : Subsingleton (Π i : Fin (orbitType M g).2.parts.toList.length,
      F[X] ⧸ Ideal.span {(g : F[X]) ^ (orbitType M g).2.parts.toList.get i}) :=
    ⟨fun x y => funext fun i => absurd i.2 (by omega)⟩
  exact Nat.card_unique

omit [Fintype F] in
/-- (1.107): the number of conjugates of `M` is `γ(n) / ∏_f c_f(Φ_M(f))`. -/
@[enumerative_combinatorics "lem_1_10_p94_num_conjugates"]
theorem card_isConj_mul_finprod [Finite F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    Nat.card {N : Matrix (Fin n) (Fin n) F // IsConj M N} *
        ∏ᶠ f : MonicIrreducible F, centralizerCount F f (orbitType M f) =
      Nat.card (GL (Fin n) F) := by
  rw [← card_centralizer_eq_finprod F M]
  have horb : Nat.card {N : Matrix (Fin n) (Fin n) F // IsConj M N} =
      Nat.card (MulAction.orbit (ConjAct (GL (Fin n) F)) M) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun N => ?_)
    rw [MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨ConjAct.toConjAct c, ?_⟩
      rwa [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, Units.mul_inv_eq_iff_eq_mul]
    · rintro ⟨g, hg⟩
      rw [ConjAct.units_smul_def, Units.mul_inv_eq_iff_eq_mul] at hg
      exact ⟨ConjAct.ofConjAct g, hg⟩
  have hstab : Nat.card (MulAction.stabilizer (ConjAct (GL (Fin n) F)) M) =
      Nat.card {A : GL (Fin n) F // (A : Matrix (Fin n) (Fin n) F) * M = M * A} := by
    refine Nat.card_congr (ConjAct.ofConjAct.toEquiv.subtypeEquiv fun g => ?_)
    rw [MulAction.mem_stabilizer_iff, ConjAct.units_smul_def, Units.mul_inv_eq_iff_eq_mul]
    rfl
  rw [horb, ← hstab, Nat.card_coe_set_eq, ← MulAction.index_stabilizer, mul_comm,
    Subgroup.card_mul_index]
  exact Nat.card_congr ConjAct.ofConjAct.toEquiv

/-! ### Proof of Theorem 1.10.4 -/

section CycleIndicatorProof

variable {F}

/-- The only element of `Par` of size `0` is the empty partition of `0`. -/
theorem par_eq_of_fst_eq_zero (l : Par) (h : l.1 = 0) : l = ⟨0, default⟩ := by
  obtain ⟨k, l⟩ := l
  simp only at h
  subst h
  rw [Subsingleton.elim l default]

/-- Two elements of `Par` with the same multiset of parts are equal. -/
theorem par_ext {l l' : Par} (h : l.2.parts = l'.2.parts) : l = l' := by
  obtain ⟨k, l⟩ := l
  obtain ⟨k', l'⟩ := l'
  have hk : k = k' := by rw [← l.parts_sum, ← l'.parts_sum, h]
  subst hk
  exact congrArg _ (Nat.Partition.ext h)

omit [Fintype F] in
/-- `centralizerCount F f λ = 1` when `λ` is the empty partition. -/
theorem centralizerCount_of_fst_eq_zero (f : MonicIrreducible F) (l : Par) (h : l.1 = 0) :
    centralizerCount F f l = 1 := by
  have hlen : l.2.parts.toList.length = 0 := by
    simp [parts_eq_zero_of_fst_eq_zero h]
  unfold centralizerCount
  have : IsEmpty (Fin l.2.parts.toList.length) := hlen ▸ inferInstance
  exact Nat.card_unique

omit [Fintype F] in
/-- `cycleVar F f λ = 1` when `λ` is the empty partition. -/
theorem cycleVar_of_fst_eq_zero (f : MonicIrreducible F) (l : Par) (h : l.1 = 0) :
    cycleVar F f l = 1 := if_pos h

/-- The weight `t_{f,λ} / c_f(λ)` of a term on the product side of Theorem 1.10.4. -/
noncomputable def cycleWeight {R : Type*} [CommRing R] [Algebra ℚ R]
    (t : MonicIrreducible F × Par → R) (f : MonicIrreducible F) (l : Par) : R :=
  (centralizerCount F f l : ℚ)⁻¹ • MvPolynomial.aeval t (cycleVar F f l)

omit [Fintype F] in
/-- `cycleWeight t f λ = 1` when `λ` is the empty partition. -/
theorem cycleWeight_of_fst_eq_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (t : MonicIrreducible F × Par → R) (f : MonicIrreducible F) (l : Par) (h : l.1 = 0) :
    cycleWeight t f l = 1 := by
  simp [cycleWeight, centralizerCount_of_fst_eq_zero f l h, cycleVar_of_fst_eq_zero f l h]

/-- The `f`-factor `∑_{λ ∈ Par} t_{f,λ} x^{|λ| deg f} / c_f(λ)` of Theorem 1.10.4. -/
noncomputable def cycleFactor {R : Type*} [CommRing R] [Algebra ℚ R]
    (t : MonicIrreducible F × Par → R) (f : MonicIrreducible F) : PowerSeries R :=
  PowerSeries.mk fun m => if (f : F[X]).natDegree ∣ m then
    ∑ l : (m / (f : F[X]).natDegree).Partition, cycleWeight t f ⟨_, l⟩ else 0

/-- The partitions of size at most `n`. -/
def parBelow (n : ℕ) : Finset Par := (range (n + 1)).sigma fun _ => univ

/-- For `j ≤ n`, a sum over the partitions of `j` equals the sum over `parBelow n` restricted
to the partitions of size `j`. -/
theorem sum_partition_eq_sum_parBelow {M : Type*} [AddCommMonoid M] (g : Par → M) {n j : ℕ}
    (hj : j ≤ n) :
    ∑ l : j.Partition, g ⟨j, l⟩ = ∑ l ∈ parBelow n, if l.1 = j then g l else 0 := by
  rw [parBelow, Finset.sum_sigma, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · exact fun h => absurd (mem_range.2 (Nat.lt_succ_of_le hj)) h

/-- The truncation of `cycleFactor t f` to the partitions of size at most `n`. -/
noncomputable def cycleFactorTrunc {R : Type*} [CommRing R] [Algebra ℚ R]
    (t : MonicIrreducible F × Par → R) (n : ℕ) (f : MonicIrreducible F) : PowerSeries R :=
  ∑ l ∈ parBelow n, PowerSeries.C (cycleWeight t f l) *
    PowerSeries.X ^ (l.1 * (f : F[X]).natDegree)

omit [Fintype F] in
/-- `cycleFactor t f` and its truncation `cycleFactorTrunc t n f` agree modulo `X ^ (n + 1)`. -/
theorem X_pow_dvd_cycleFactor_sub_trunc {R : Type*} [CommRing R] [Algebra ℚ R]
    (t : MonicIrreducible F × Par → R) (f : MonicIrreducible F) (n : ℕ) :
    PowerSeries.X ^ (n + 1) ∣ cycleFactor t f - cycleFactorTrunc t n f := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  have hd := f.2.2.natDegree_pos
  rw [map_sub, sub_eq_zero, cycleFactor, PowerSeries.coeff_mk, cycleFactorTrunc, map_sum]
  simp only [PowerSeries.coeff_C_mul_X_pow]
  split_ifs with hdm
  · obtain ⟨k, rfl⟩ := hdm
    rw [sum_partition_eq_sum_parBelow (cycleWeight t f) (n := n)
      (le_trans (Nat.div_le_self _ _) (Nat.lt_succ_iff.1 hm))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Nat.mul_div_cancel_left k hd]
    by_cases hl : l.1 = k
    · rw [if_pos hl, if_pos (by rw [hl, mul_comm])]
    · rw [if_neg hl, if_neg]
      intro h
      exact hl (Nat.eq_of_mul_eq_mul_left hd (by rw [h, mul_comm]))
  · symm
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [if_neg]
    rintro h
    exact hdm ⟨l.1, by rw [h, mul_comm]⟩

omit [Fintype F] in
/-- The constant coefficient of `cycleFactor t f` is `1`. -/
theorem coeff_zero_cycleFactor {R : Type*} [CommRing R] [Algebra ℚ R]
    (t : MonicIrreducible F × Par → R) (f : MonicIrreducible F) :
    PowerSeries.coeff 0 (cycleFactor t f) = 1 := by
  rw [cycleFactor, PowerSeries.coeff_mk, if_pos (dvd_zero _),
    Finset.sum_eq_card_nsmul (b := 1)
      (fun l _ => cycleWeight_of_fst_eq_zero t f _ (Nat.zero_div _)),
    Finset.card_univ, Nat.zero_div]
  simp

omit [Fintype F] in
/-- If `n < deg f`, then `cycleFactor t f ≡ 1` modulo `X ^ (n + 1)`. -/
theorem X_pow_dvd_cycleFactor_sub_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (t : MonicIrreducible F × Par → R) (f : MonicIrreducible F) {n : ℕ}
    (hn : n < (f : F[X]).natDegree) :
    PowerSeries.X ^ (n + 1) ∣ cycleFactor t f - 1 := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp [coeff_zero_cycleFactor]
  · rw [cycleFactor, PowerSeries.coeff_mk, if_neg, PowerSeries.coeff_one, if_neg hm0.ne', sub_zero]
    intro hdm
    have := Nat.le_of_dvd hm0 hdm
    omega

omit [Fintype F] in
/-- Over a finite field there are only finitely many monic irreducible polynomials of degree at
most `n`. -/
theorem finite_setOf_natDegree_le [Finite F] (n : ℕ) :
    {f : MonicIrreducible F | (f : F[X]).natDegree ≤ n}.Finite := by
  have h : {p : F[X] | p.natDegree ≤ n}.Finite := by
    refine Set.Finite.of_finite_image (f := fun p : F[X] => fun i : Fin (n + 1) => p.coeff i)
      (Set.toFinite _) ?_
    intro p hp q hq hpq
    ext i
    by_cases hi : i ≤ n
    · exact congrFun hpq ⟨i, Nat.lt_succ_of_le hi⟩
    · have hp' : p.natDegree < i := lt_of_le_of_lt hp (not_le.1 hi)
      have hq' : q.natDegree < i := lt_of_le_of_lt hq (not_le.1 hi)
      rw [coeff_eq_zero_of_natDegree_lt hp', coeff_eq_zero_of_natDegree_lt hq']
  exact h.preimage Subtype.val_injective.injOn

omit [Fintype F] in
/-- For an `n × n` matrix `M`, only finitely many `f` have `|orbitType M f| ≠ 0`, and
`∑_f |orbitType M f| · deg f = n`. -/
theorem orbitType_fst_finite_and_finsum {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    (Function.support fun f => (orbitType M f).1).Finite ∧
      ∑ᶠ f, (orbitType M f).1 * (f : F[X]).natDegree = n := by
  have hch := charpoly_eq_finprod_orbitType M
  have hsupp : (Function.mulSupport fun f : MonicIrreducible F =>
      (f : F[X]) ^ (orbitType M f).1) = Function.support fun f => (orbitType M f).1 := by
    ext f
    simp only [Function.mem_mulSupport, Function.mem_support, ne_eq]
    exact ⟨fun h h0 => h (by rw [h0, pow_zero]),
      fun h h1 => f.2.2.not_isUnit ((isUnit_pow_iff h).1 (h1 ▸ isUnit_one))⟩
  have hfin : (Function.support fun f => (orbitType M f).1).Finite := by
    by_contra hinf
    have hinf' : (Function.mulSupport fun f : MonicIrreducible F =>
        (f : F[X]) ^ (orbitType M f).1).Infinite := by rwa [hsupp]
    rw [finprod_of_infinite_mulSupport hinf'] at hch
    have := M.charpoly_natDegree_eq_dim
    rw [hch, natDegree_one, Fintype.card_fin] at this
    subst this
    apply hinf
    convert Set.finite_empty
    ext f
    simp [orbitType]
  refine ⟨hfin, ?_⟩
  have h1 : (∏ᶠ f : MonicIrreducible F, (f : F[X]) ^ (orbitType M f).1) =
      ∏ f ∈ hfin.toFinset, (f : F[X]) ^ (orbitType M f).1 :=
    finprod_eq_prod_of_mulSupport_subset _ (by rw [hsupp, Set.Finite.coe_toFinset])
  have h2 : (∑ᶠ f : MonicIrreducible F, (orbitType M f).1 * (f : F[X]).natDegree) =
      ∑ f ∈ hfin.toFinset, (orbitType M f).1 * (f : F[X]).natDegree := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro f hf
    rw [Set.Finite.coe_toFinset]
    exact fun h => hf (by simp [h])
  have := M.charpoly_natDegree_eq_dim
  rw [hch, h1, natDegree_prod_of_monic _ _ (fun f _ => f.2.1.pow _), Fintype.card_fin] at this
  rw [h2]
  exact (Finset.sum_congr rfl fun f _ => (f.2.1.natDegree_pow _).symm).trans this

omit [Fintype F] in
/-- If `∑_f |Φ f| · deg f = n` with finite support, then each term `|Φ f| · deg f` is at most
`n`. -/
theorem fst_mul_natDegree_le_of_finsum {Φ : MonicIrreducible F → Par}
    (hfin : (Function.support fun f => (Φ f).1).Finite) {n : ℕ}
    (hn : ∑ᶠ f, (Φ f).1 * (f : F[X]).natDegree = n) (f : MonicIrreducible F) :
    (Φ f).1 * (f : F[X]).natDegree ≤ n := by
  rw [← hn]
  refine single_le_finsum (f := fun g => (Φ g).1 * (g : F[X]).natDegree) f
    (hfin.subset fun g hg => ?_) fun _ => Nat.zero_le _
  exact fun h => hg (by simp [h])

omit [Fintype F] in
/-- If `∑_f |Φ f| · deg f = n` with finite support and `n < deg f`, then `|Φ f| = 0`. -/
theorem fst_eq_zero_of_finsum {Φ : MonicIrreducible F → Par}
    (hfin : (Function.support fun f => (Φ f).1).Finite) {n : ℕ}
    (hn : ∑ᶠ f, (Φ f).1 * (f : F[X]).natDegree = n) {f : MonicIrreducible F}
    (hf : n < (f : F[X]).natDegree) : (Φ f).1 = 0 := by
  have h := fst_mul_natDegree_le_of_finsum hfin hn f
  by_contra hk
  have := Nat.le_mul_of_pos_left (f : F[X]).natDegree (Nat.pos_of_ne_zero hk)
  omega

/-- The coefficient sum of `Z_n` grouped by orbit types. -/
theorem aeval_matrixCycleIndicator_eq_sum_image [DecidableEq (MonicIrreducible F → Par)]
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (t : MonicIrreducible F × Par → R) (n : ℕ) (S : Finset (MonicIrreducible F))
    (hS : ∀ f, f ∉ S → n < (f : F[X]).natDegree) :
    MvPolynomial.aeval t (matrixCycleIndicator F n) =
      ∑ Φ ∈ univ.image (fun M : Matrix (Fin n) (Fin n) F => orbitType M),
        ∏ f : S, cycleWeight t (f : MonicIrreducible F) (Φ f) := by
  classical
  rw [matrixCycleIndicator, map_smul, map_sum]
  simp only [cycleMonomial]
  rw [Finset.sum_comp (fun Φ : MonicIrreducible F → Par =>
      MvPolynomial.aeval t (∏ᶠ f, cycleVar F f (Φ f))) (fun M => orbitType M), Finset.smul_sum]
  refine Finset.sum_congr rfl fun Φ hΦ => ?_
  obtain ⟨M, -, rfl⟩ := Finset.mem_image.1 hΦ
  obtain ⟨hfin, hsum⟩ := orbitType_fst_finite_and_finsum M
  have hsub : ∀ f, f ∉ S → (orbitType M f).1 = 0 := fun f hf =>
    fst_eq_zero_of_finsum hfin hsum (hS f hf)
  have hfib : #{N ∈ (univ : Finset (Matrix (Fin n) (Fin n) F)) | orbitType N = orbitType M} =
      Nat.card {N // IsConj M N} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext N
    simp [isConj_iff_orbitType_eq, eq_comm]
  have hprod := card_isConj_mul_finprod F M
  rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ (fun f hf => by_contra fun h =>
    hf (centralizerCount_of_fst_eq_zero _ _ (hsub f h)))] at hprod
  rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ (fun f hf => by_contra fun h =>
    hf (cycleVar_of_fst_eq_zero _ _ (hsub f h))), map_prod, hfib]
  have hγ : (Nat.card (GL (Fin n) F) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hq : ((Nat.card {N // IsConj M N} : ℕ) : ℚ) *
      ∏ f ∈ S, (centralizerCount F f (orbitType M f) : ℚ) = Nat.card (GL (Fin n) F) := by
    exact_mod_cast hprod
  obtain ⟨hN, hP⟩ := mul_ne_zero_iff.1 (hq.trans_ne hγ)
  have key : (1 / (Nat.card (GL (Fin n) F) : ℚ)) * (Nat.card {N // IsConj M N} : ℚ) =
      ∏ f ∈ S, ((centralizerCount F f (orbitType M f) : ℚ))⁻¹ := by
    rw [Finset.prod_inv_distrib, ← hq]
    field_simp
  simp only [cycleWeight, Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod]
  rw [Finset.prod_coe_sort S (fun f => ((centralizerCount F f (orbitType M f) : ℚ))⁻¹),
    Finset.prod_coe_sort S (fun f => cycleVar F f (orbitType M f)), ← key, map_mul,
    mul_assoc]
  congr 2
  simp

omit [Fintype F] in
/-- Modulo `X^(n+1)`, the product of `cycleFactor t f` over `s ⊇ S` agrees with the product of
the truncations over `S`, when every `f ∉ S` has degree greater than `n`. -/
theorem coeff_prod_cycleFactor_eq_coeff_prod_trunc {R : Type*} [CommRing R] [Algebra ℚ R]
    (t : MonicIrreducible F × Par → R) (n : ℕ) {S s : Finset (MonicIrreducible F)}
    (hsS : S ⊆ s) (hS : ∀ f, f ∉ S → n < (f : F[X]).natDegree) :
    PowerSeries.coeff n (∏ f ∈ s, cycleFactor t f) =
      PowerSeries.coeff n (∏ f : S, cycleFactorTrunc t n (f : MonicIrreducible F)) := by
  let I : Ideal (PowerSeries R) := Ideal.span {PowerSeries.X ^ (n + 1)}
  have key : Ideal.Quotient.mk I (∏ f ∈ s, cycleFactor t f) =
      Ideal.Quotient.mk I (∏ f : S, cycleFactorTrunc t n (f : MonicIrreducible F)) := by
    rw [map_prod, map_prod, Finset.prod_coe_sort S
      (fun f => Ideal.Quotient.mk I (cycleFactorTrunc t n f)),
      ← Finset.prod_subset hsS (f := fun f => Ideal.Quotient.mk I (cycleFactor t f)) ?_]
    · exact Finset.prod_congr rfl fun f _ => Ideal.Quotient.eq.2
        (Ideal.mem_span_singleton.2 (X_pow_dvd_cycleFactor_sub_trunc t f n))
    · intro f _ hf
      rw [← map_one (Ideal.Quotient.mk I)]
      exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2
        (X_pow_dvd_cycleFactor_sub_one t f (hS f hf)))
  have h := PowerSeries.X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 key)) n
    n.lt_succ_self
  rwa [map_sub, sub_eq_zero] at h

omit [Fintype F] in
/-- The `n`-th coefficient of `∏_{f ∈ S} cycleFactorTrunc t n f` as a sum over tuples of
partitions of total weight `n`. -/
theorem coeff_prod_cycleFactorTrunc [DecidableEq (MonicIrreducible F)]
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (t : MonicIrreducible F × Par → R) (n : ℕ) (S : Finset (MonicIrreducible F)) :
    PowerSeries.coeff n (∏ f : S, cycleFactorTrunc t n (f : MonicIrreducible F)) =
      ∑ p ∈ (Fintype.piFinset fun _ : S => parBelow n).filter
          (fun p => n = ∑ f : S, (p f).1 * ((f : MonicIrreducible F) : F[X]).natDegree),
        ∏ f : S, cycleWeight t (f : MonicIrreducible F) (p f) := by
  simp only [cycleFactorTrunc]
  rw [Finset.prod_univ_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
    PowerSeries.coeff_C_mul_X_pow]

/-- Restricting orbit types of `n × n` matrices to `S ⊇ {f : deg f ≤ n}` identifies them with
the tuples of partitions of total weight `n`. -/
theorem sum_image_orbitType_eq_sum_filter_piFinset [DecidableEq (MonicIrreducible F)]
    [DecidableEq (MonicIrreducible F → Par)]
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (t : MonicIrreducible F × Par → R) (n : ℕ) (S : Finset (MonicIrreducible F))
    (hS : ∀ f, f ∉ S → n < (f : F[X]).natDegree) :
    ∑ Φ ∈ univ.image (fun M : Matrix (Fin n) (Fin n) F => orbitType M),
        ∏ f : S, cycleWeight t (f : MonicIrreducible F) (Φ f) =
      ∑ p ∈ (Fintype.piFinset fun _ : S => parBelow n).filter
          (fun p => n = ∑ f : S, (p f).1 * ((f : MonicIrreducible F) : F[X]).natDegree),
        ∏ f : S, cycleWeight t (f : MonicIrreducible F) (p f) := by
  apply Finset.sum_nbij (fun Φ (f : S) => Φ f)
  · intro Φ hΦ
    obtain ⟨M, -, rfl⟩ := Finset.mem_image.1 hΦ
    obtain ⟨hfin, hsum⟩ := orbitType_fst_finite_and_finsum M
    simp only [Finset.mem_filter, Fintype.mem_piFinset, parBelow, Finset.mem_sigma,
      Finset.mem_range, Finset.mem_univ, and_true]
    refine ⟨fun f => ?_, ?_⟩
    · have h1 := fst_mul_natDegree_le_of_finsum hfin hsum f
      have h2 := Nat.le_mul_of_pos_right (orbitType M (f : MonicIrreducible F)).1
        ((f : MonicIrreducible F).2.2.natDegree_pos)
      omega
    · conv_lhs => rw [← hsum]
      rw [finsum_eq_sum_of_support_subset (s := S) _ ?_, ← Finset.sum_coe_sort S]
      intro f hf
      by_contra h
      exact hf (show _ * _ = 0 by rw [fst_eq_zero_of_finsum hfin hsum (hS f h), zero_mul])
  · intro Φ hΦ Ψ hΨ h
    obtain ⟨M, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hΦ)
    obtain ⟨N, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hΨ)
    obtain ⟨hfinM, hsumM⟩ := orbitType_fst_finite_and_finsum M
    obtain ⟨hfinN, hsumN⟩ := orbitType_fst_finite_and_finsum N
    funext f
    by_cases hf : f ∈ S
    · exact congrFun h ⟨f, hf⟩
    · rw [par_eq_of_fst_eq_zero _ (fst_eq_zero_of_finsum hfinM hsumM (hS f hf)),
        par_eq_of_fst_eq_zero _ (fst_eq_zero_of_finsum hfinN hsumN (hS f hf))]
  · intro p hp
    have hp' := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
    let Φ : MonicIrreducible F → Par := fun f => if h : f ∈ S then p ⟨f, h⟩ else ⟨0, default⟩
    have hΦS : ∀ f, f ∉ S → (Φ f).1 = 0 := fun f hf => by simp [Φ, hf]
    have hfin : (Function.support fun f => (Φ f).1).Finite :=
      S.finite_toSet.subset fun f hf => by_contra fun h => hf (hΦS f h)
    have hsum : ∑ᶠ f, (Φ f).1 * (f : F[X]).natDegree = n := by
      rw [finsum_eq_sum_of_support_subset (s := S) _ ?_, ← Finset.sum_coe_sort S, hp']
      · refine Finset.sum_congr rfl fun f _ => ?_
        simp [Φ, f.2]
      · intro f hf
        by_contra h
        exact hf (show _ * _ = 0 by rw [hΦS f h, zero_mul])
    obtain ⟨M, hM⟩ := exists_orbitType_eq Φ hfin hsum
    refine ⟨Φ, Finset.mem_coe.2 (Finset.mem_image.2 ⟨M, Finset.mem_univ _, hM⟩), ?_⟩
    funext f
    simp [Φ, f.2]
  · exact fun _ _ => rfl

/-- For `s ⊇ {f : deg f ≤ n}`, the `n`-th coefficient of `∏_{f ∈ s} cycleFactor t f` is
`Z_n(t)`. -/
theorem coeff_prod_cycleFactor {R : Type*} [CommRing R] [Algebra ℚ R]
    (t : MonicIrreducible F × Par → R) (n : ℕ) (s : Finset (MonicIrreducible F))
    (hs : (finite_setOf_natDegree_le (F := F) n).toFinset ⊆ s) :
    PowerSeries.coeff n (∏ f ∈ s, cycleFactor t f) =
      MvPolynomial.aeval t (matrixCycleIndicator F n) := by
  classical
  have hS : ∀ f, f ∉ (finite_setOf_natDegree_le (F := F) n).toFinset →
      n < (f : F[X]).natDegree := fun f hf => by simp at hf; omega
  rw [coeff_prod_cycleFactor_eq_coeff_prod_trunc t n hs hS, coeff_prod_cycleFactorTrunc,
    aeval_matrixCycleIndicator_eq_sum_image t n _ hS,
    sum_image_orbitType_eq_sum_filter_piFinset t n _ hS]

end CycleIndicatorProof

open PowerSeries.WithPiTopology in
/-- Theorem 1.10.4, (1.105):
`∑_n Z_n(t; q) x^n = ∏_{f ∈ I} ∑_{λ ∈ Par} t_{f,λ} x^{|λ| deg f} / c_f(λ)`,
for every specialization `t_{f,λ} ↦ t(f, λ)` of the indeterminates into a commutative
`ℚ`-algebra (with any topology); the polynomial identity is the case `t = X`. -/
@[enumerative_combinatorics "thm_1_10_4"]
theorem hasProd_matrixCycleIndicator (R : Type*) [CommRing R] [Algebra ℚ R] [TopologicalSpace R]
    (t : MonicIrreducible F × Par → R) :
    HasProd (fun f : MonicIrreducible F => PowerSeries.mk fun m =>
        if (f : F[X]).natDegree ∣ m then
          ∑ l : (m / (f : F[X]).natDegree).Partition,
            (centralizerCount F f ⟨_, l⟩ : ℚ)⁻¹ • MvPolynomial.aeval t (cycleVar F f ⟨_, l⟩)
        else 0)
      (PowerSeries.mk fun n => MvPolynomial.aeval t (matrixCycleIndicator F n)) := by
  change HasProd (cycleFactor t) _
  unfold HasProd
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  rw [PowerSeries.coeff_mk]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (finite_setOf_natDegree_le (F := F) n).toFinset]
    with s hs
  exact (coeff_prod_cycleFactor t n s hs).symm

/-- The `F[X]`-module `(F[X]/(X - a))^m` is `F^m` with `X` acting as `a`, so its automorphisms are
counted by `#GL(m, F)`. -/
private theorem card_aut_pi_quotient_X_sub_C {F : Type*} [Field F] (a : F) {m : ℕ}
    (e : Fin m → ℕ)
    (he : ∀ i, e i = 1) :
    Nat.card ((Π i : Fin m, F[X] ⧸ Ideal.span {(X - C a) ^ e i}) ≃ₗ[F[X]]
      (Π i : Fin m, F[X] ⧸ Ideal.span {(X - C a) ^ e i})) = Nat.card (GL (Fin m) F) := by
  have hsmul : ∀ (p : F[X]) (v : Π i : Fin m, F[X] ⧸ Ideal.span {(X - C a) ^ e i}),
      p • v = (eval a p) • v := by
    intro p v
    funext i
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (v i)
    simp only [Pi.smul_apply]
    rw [← hq, Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply F F[X],
      Ideal.Quotient.algebraMap_eq, Polynomial.algebraMap_apply, ← map_mul, ← map_mul,
      Ideal.Quotient.eq, Ideal.mem_span_singleton, he i, pow_one, ← sub_mul]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    exact dvd_mul_of_dvd_left X_sub_C_dvd_sub_C_eval _
  have h1 : ((Π i : Fin m, F[X] ⧸ Ideal.span {(X - C a) ^ e i}) ≃ₗ[F[X]]
      (Π i : Fin m, F[X] ⧸ Ideal.span {(X - C a) ^ e i})) ≃
      ((Π i : Fin m, F[X] ⧸ Ideal.span {(X - C a) ^ e i}) ≃ₗ[F]
      (Π i : Fin m, F[X] ⧸ Ideal.span {(X - C a) ^ e i})) :=
    { toFun := fun E => E.restrictScalars F
      invFun := fun E =>
        { E with
          map_smul' := fun p v => by
            change E (p • v) = p • E v
            rw [hsmul, hsmul, map_smul] }
      left_inv := fun E => by ext; rfl
      right_inv := fun E => by ext; rfl }
  have hI : ∀ i, Ideal.span {(X - C a) ^ e i} = Ideal.span {X - C a} := fun i => by
    rw [he i, pow_one]
  let φ : (Π i : Fin m, F[X] ⧸ Ideal.span {(X - C a) ^ e i}) ≃ₗ[F] (Fin m → F) :=
    LinearEquiv.piCongrRight fun i =>
      ((Ideal.quotientEquivAlgOfEq F (hI i)).trans (quotientSpanXSubCAlgEquiv a)).toLinearEquiv
  rw [Nat.card_congr (h1.trans (linearEquivAutCongr φ))]
  exact Nat.card_congr ((Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv F (Fin m → F))).toEquiv.symm)

omit [Fintype F] in
/-- Lemma 1.10.5: `c_{z-a}(⟨1^k⟩) = γ(k)`. -/
@[enumerative_combinatorics "lem_1_10_5"]
theorem centralizerCount_X_sub_C_replicate [Finite F] (a : F) (k : ℕ) :
    centralizerCount F ⟨X - C a, monic_X_sub_C a, irreducible_X_sub_C a⟩
        ⟨_, Nat.Partition.ofMultiset (Multiset.replicate k 1)⟩ =
      Nat.card (GL (Fin k) F) := by
  have hparts : (Nat.Partition.ofMultiset (Multiset.replicate k 1)).parts =
      Multiset.replicate k 1 := by
    rw [Nat.Partition.ofMultiset_parts, Multiset.filter_eq_self]
    intro x hx
    rw [Multiset.eq_of_mem_replicate hx]
    exact one_ne_zero
  have hlen : (Nat.Partition.ofMultiset (Multiset.replicate k 1)).parts.toList.length = k := by
    rw [Multiset.length_toList, hparts, Multiset.card_replicate]
  have hget :
      ∀ i, (Nat.Partition.ofMultiset (Multiset.replicate k 1)).parts.toList.get i = 1 := by
    intro i
    have := List.get_mem (Nat.Partition.ofMultiset (Multiset.replicate k 1)).parts.toList i
    rw [Multiset.mem_toList] at this
    generalize (Nat.Partition.ofMultiset (Multiset.replicate k 1)).parts.toList.get i = x
      at this ⊢
    rw [hparts] at this
    exact Multiset.eq_of_mem_replicate this
  unfold centralizerCount
  rw [card_aut_pi_quotient_X_sub_C a _ hget, hlen]

end EnumerativeCombinatorics
