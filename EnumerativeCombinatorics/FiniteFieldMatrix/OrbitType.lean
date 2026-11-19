/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.FiniteFieldMatrix.OrbitTypeCount
public import Mathlib.Algebra.Module.PID
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Quotient.Pi
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Separation.Lemmas

/-!
# Orbit types of matrices under conjugation (Section 1.10.1)

The orbit type `Φ_M : I(K) → Par` of a square matrix `M` over a field `K`, which classifies `M`
up to conjugation by `GL(n, K)`; the number `β(n, q)` of monic irreducible polynomials of
degree `n` over `F_q`; and the number `ω(n, q)` of conjugacy classes of `Mat(n, q)`
(Stanley, *Enumerative Combinatorics* Vol. 1, Section 1.10, pp. 89-92).

The orbit type is defined by the ranks of the powers of `f(M)`: if `r_i` is the rank of
`f(M)^i` and `d = deg f`, the number of parts of `Φ_M(f)` equal to `i` is
`((r_{i-1} - r_i) - (r_i - r_{i+1})) / d`. That this is the partition of the decomposition
(1.101) is `orbitType_moduleDecomposition`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

section OrbitType

variable {K : Type*} [Field K] {n : ℕ}

/-! ### Ranks of powers of `f(M)` on a direct sum of cyclic modules -/

/-- The dimension of the cokernel of multiplication by `g` is invariant under `K[X]`-linear
equivalences. -/
theorem finrank_quotient_range_lsmul_congr {N P : Type*} [AddCommGroup N] [Module K[X] N]
    [Module K N] [IsScalarTower K K[X] N] [AddCommGroup P] [Module K[X] P] [Module K P]
    [IsScalarTower K K[X] P] (e : N ≃ₗ[K[X]] P) (g : K[X]) :
    Module.finrank K (N ⧸ LinearMap.range (LinearMap.lsmul K[X] N g)) =
      Module.finrank K (P ⧸ LinearMap.range (LinearMap.lsmul K[X] P g)) := by
  have h : (LinearMap.range (LinearMap.lsmul K[X] N g)).map (e : N →ₗ[K[X]] P) =
      LinearMap.range (LinearMap.lsmul K[X] P g) := by
    rw [← LinearMap.range_comp]
    have : (e : N →ₗ[K[X]] P) ∘ₗ LinearMap.lsmul K[X] N g =
        LinearMap.lsmul K[X] P g ∘ₗ (e : N →ₗ[K[X]] P) := by
      ext x; simp
    rw [this, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e)]
  exact ((Submodule.Quotient.equiv _ _ e h).restrictScalars K).finrank_eq

/-- The cokernel of multiplication by `g` on a finite product is the product of the cokernels. -/
theorem finrank_quotient_range_lsmul_pi {ι : Type*} [Fintype ι]
    (Q : ι → Type*) [∀ j, AddCommGroup (Q j)] [∀ j, Module K[X] (Q j)] [∀ j, Module K (Q j)]
    [∀ j, IsScalarTower K K[X] (Q j)] [∀ j, Module.Finite K (Q j)] (g : K[X]) :
    Module.finrank K ((Π j, Q j) ⧸ LinearMap.range (LinearMap.lsmul K[X] (Π j, Q j) g)) =
      ∑ j, Module.finrank K (Q j ⧸ LinearMap.range (LinearMap.lsmul K[X] (Q j) g)) := by
  classical
  have h : LinearMap.range (LinearMap.lsmul K[X] (Π j, Q j) g) =
      Submodule.pi Set.univ (fun j => LinearMap.range (LinearMap.lsmul K[X] (Q j) g)) := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.lsmul_apply, Submodule.mem_pi, Set.mem_univ,
      forall_const]
    constructor
    · rintro ⟨y, rfl⟩ j
      exact ⟨y j, rfl⟩
    · intro hx
      choose y hy using hx
      exact ⟨y, funext hy⟩
  rw [((Submodule.quotEquivOfEq _ _ h).restrictScalars K).finrank_eq,
    ((Submodule.quotientPi _).restrictScalars K).finrank_eq, Module.finrank_pi_fintype]

/-- The cokernel of multiplication by `g` on `K[X]/I` is `K[X]/(I + (g))`. -/
theorem finrank_quotient_range_lsmul_quotient (I : Ideal K[X]) (g : K[X]) :
    Module.finrank K ((K[X] ⧸ I) ⧸ LinearMap.range (LinearMap.lsmul K[X] (K[X] ⧸ I) g)) =
      Module.finrank K (K[X] ⧸ (I ⊔ Ideal.span {g})) := by
  have h : LinearMap.range (LinearMap.lsmul K[X] (K[X] ⧸ I) g) =
      Submodule.map (Submodule.mkQ I) (Ideal.span {g}) := by
    ext x
    induction x using Submodule.Quotient.induction_on with
    | H a =>
      simp only [LinearMap.mem_range, LinearMap.lsmul_apply, Submodule.mem_map,
        Submodule.mkQ_apply]
      constructor
      · rintro ⟨y, hy⟩
        induction y using Submodule.Quotient.induction_on with
        | H b =>
          refine ⟨g * b, Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self g), ?_⟩
          rw [← hy]; rfl
      · rintro ⟨b, hb, hb'⟩
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
        refine ⟨Submodule.Quotient.mk c, ?_⟩
        rw [← hb', mul_comm]; rfl
  rw [((Submodule.quotEquivOfEq _ _ h).restrictScalars K).finrank_eq,
    ((Submodule.quotientQuotientEquivQuotientSup _ _).restrictScalars K).finrank_eq]

/-- For monic irreducible `p` and `f`, `dim K[X]/((p^e) + (f^i))` is `min e i * deg f` if
`p = f` and `0` otherwise. -/
theorem finrank_quotient_span_pow_sup_span_pow {p f : K[X]} [Decidable (p = f)]
    (hp : p.Monic ∧ Irreducible p) (hf : f.Monic ∧ Irreducible f) (e i : ℕ) :
    Module.finrank K (K[X] ⧸ (Ideal.span {p ^ e} ⊔ Ideal.span {f ^ i})) =
      if p = f then min e i * f.natDegree else 0 := by
  split_ifs with hpf
  · subst hpf
    rcases le_total e i with h | h
    · rw [sup_eq_left.mpr (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow p h)),
        finrank_quotient_span_eq_natDegree, hp.1.natDegree_pow, min_eq_left h]
    · rw [sup_eq_right.mpr (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow p h)),
        finrank_quotient_span_eq_natDegree, hp.1.natDegree_pow, min_eq_right h]
  · have hcop : IsCoprime p f := by
      rw [hp.2.coprime_iff_not_dvd]
      intro hdvd
      exact hpf (eq_of_monic_of_associated hp.1 hf.1 (hp.2.associated_of_dvd hf.2 hdvd))
    rw [Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_span_singleton_iff _ _).mpr
      (hcop.pow (m := e) (n := i))), ← Ideal.span_singleton_one,
      finrank_quotient_span_eq_natDegree, natDegree_one]

/-- `rank g(M) + dim (K[M] / g K[M]) = n`. -/
theorem rank_aeval_add_finrank_quotient (M : Matrix (Fin n) (Fin n) K) (g : K[X]) :
    (aeval M g).rank + Module.finrank K (Module.AEval' (Matrix.toLin' M) ⧸
      LinearMap.range (LinearMap.lsmul K[X] (Module.AEval' (Matrix.toLin' M)) g)) = n := by
  set φ := Matrix.toLin' M
  set N := Module.AEval' φ
  set L := LinearMap.lsmul K[X] N g
  have h1 : (aeval M g).rank = Module.finrank K (LinearMap.range (L.restrictScalars K)) := by
    have hT : (aeval M g).mulVecLin = aeval φ g := by
      rw [← Matrix.toLin'_apply']
      exact (aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)) M g).symm
    have hc : L.restrictScalars K ∘ₗ (Module.AEval'.of φ : _ →ₗ[K] N) =
        (Module.AEval'.of φ : _ →ₗ[K] N) ∘ₗ aeval φ g := by
      ext v
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.restrictScalars_apply, L, LinearMap.lsmul_apply]
      rw [← Module.AEval.of_aeval_smul]
      rfl
    have hr : LinearMap.range (L.restrictScalars K) =
        (LinearMap.range (aeval φ g)).map (Module.AEval'.of φ : _ →ₗ[K] N) := by
      rw [← LinearMap.range_comp, ← hc,
        LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
    rw [Matrix.rank, hT, hr, LinearEquiv.finrank_map_eq]
  have h2 : Module.finrank K N = n := by
    rw [← (Module.AEval'.of φ).finrank_eq, Module.finrank_fin_fun]
  rw [h1, LinearMap.range_restrictScalars,
    ← ((Submodule.Quotient.restrictScalarsEquiv K (LinearMap.range L))).finrank_eq, add_comm,
    Submodule.finrank_quotient_add_finrank, h2]

/-- For `1 ≤ i`, the second difference at `i` of `i ↦ ∑_{j ∈ F} min(e_j, i)` is the number of
`j ∈ F` with `e_j = i`. -/
theorem sum_min_second_difference {ι : Type*} (F : Finset ι) (e : ι → ℕ) {i : ℕ} (hi : 1 ≤ i) :
    ((∑ j ∈ F, min (e j) i) - ∑ j ∈ F, min (e j) (i - 1)) -
      ((∑ j ∈ F, min (e j) (i + 1)) - ∑ j ∈ F, min (e j) i) = #{j ∈ F | e j = i} := by
  rw [← sum_tsub_distrib _ (fun j _ => min_le_min_left _ (Nat.sub_le i 1)),
    ← sum_tsub_distrib _ (fun j _ => min_le_min_left _ (Nat.le_succ i)),
    ← sum_tsub_distrib _ (fun j _ => by omega), card_filter]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> omega

/-- If `r i = n - d ∑_{j ∈ F} min(e_j, i)` with all `e_j` positive, then the partition read off
from the second differences of `r` has parts `e_j`, `j ∈ F`. -/
theorem parts_ofMultiset_sum_replicate {ι : Type*} (F : Finset ι) (e : ι → ℕ)
    (he : ∀ j ∈ F, 0 < e j) (d : ℕ) (hd : 0 < d) (r : ℕ → ℕ)
    (hr : ∀ i, r i + d * ∑ j ∈ F, min (e j) i = n) :
    (Nat.Partition.ofMultiset (∑ i ∈ Icc 1 n,
      Multiset.replicate (((r (i - 1) - r i) - (r i - r (i + 1))) / d) i)).parts =
      F.val.map e := by
  classical
  set C : ℕ → ℕ := fun i => ∑ j ∈ F, min (e j) i with hC
  have hmono : ∀ i k, i ≤ k → C i ≤ C k := fun i k hik =>
    sum_le_sum fun j _ => min_le_min_left _ hik
  have hkey : ∀ i, 1 ≤ i →
      ((r (i - 1) - r i) - (r i - r (i + 1))) / d = #{j ∈ F | e j = i} := by
    intro i hi
    rw [← sum_min_second_difference F e hi]
    have h1 := hr (i - 1); have h2 := hr i; have h3 := hr (i + 1)
    have hA : d * C (i - 1) ≤ d * C i := Nat.mul_le_mul_left _ (hmono _ _ (Nat.sub_le i 1))
    have hB : d * C i ≤ d * C (i + 1) := Nat.mul_le_mul_left _ (hmono _ _ (Nat.le_succ i))
    have : ((r (i - 1) - r i) - (r i - r (i + 1))) =
        d * ((C i - C (i - 1)) - (C (i + 1) - C i)) := by
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_sub]
      simp only [C] at hA hB ⊢
      omega
    rw [this, Nat.mul_div_cancel_left _ hd]
  have hle : ∀ j ∈ F, e j ≤ n := by
    intro j hj
    by_contra hlt
    have h1 : min (e j) (n + 1) ≤ C (n + 1) :=
      single_le_sum (f := fun j => min (e j) (n + 1)) (fun _ _ => Nat.zero_le _) hj
    have h2 := hr (n + 1)
    have h3 : n + 1 ≤ d * C (n + 1) := le_trans (by omega) (Nat.le_mul_of_pos_left _ hd)
    simp only [C] at h3
    omega
  ext a
  simp only [Nat.Partition.ofMultiset, Nat.Partition.ofSums, Multiset.count_filter,
    Multiset.count_sum', Multiset.count_replicate, Multiset.count_map]
  rw [Finset.sum_ite_eq']
  have hR : (Multiset.filter (fun j => a = e j) F.val).card = #{j ∈ F | e j = a} := by
    simp only [eq_comm (a := a)]; rfl
  rw [hR]
  by_cases ha : a = 0
  · subst ha
    rw [if_neg (not_not.mpr rfl), eq_comm, card_eq_zero, filter_eq_empty_iff]
    intro j hj h
    have := he j hj
    omega
  · rw [if_pos ha]
    split_ifs with hmem
    · exact hkey a (mem_Icc.mp hmem).1
    · rw [eq_comm, card_eq_zero, filter_eq_empty_iff]
      intro j hj h
      exact hmem (mem_Icc.mpr ⟨by omega, h ▸ hle j hj⟩)

/-- If `K[M]` is a finite direct sum of cyclic modules `K[u]/(p_j^{e_j})` with `p_j ∈ I(K)` and
`e_j ≥ 1`, then the parts of `Φ_M(f)` are the exponents `e_j` with `p_j = f`. -/
@[enumerative_combinatorics "lem_1_10_p90_orbit_type_of_decomp"]
theorem orbitType_parts_of_linearEquiv (M : Matrix (Fin n) (Fin n) K) {ι : Type*} [Fintype ι]
    [DecidableEq (MonicIrreducible K)] (p : ι → MonicIrreducible K) (e : ι → ℕ)
    (he : ∀ j, 0 < e j)
    (hM : Nonempty (Module.AEval' (Matrix.toLin' M) ≃ₗ[K[X]]
      Π j, K[X] ⧸ Ideal.span {(p j : K[X]) ^ e j}))
    (f : MonicIrreducible K) :
    (orbitType M f).2.parts = ((univ.filter fun j => p j = f).val.map e) := by
  obtain ⟨E⟩ := hM
  have hd : 0 < (f : K[X]).natDegree := f.2.2.natDegree_pos
  have hfin : ∀ j, Module.Finite K (K[X] ⧸ Ideal.span {(p j : K[X]) ^ e j}) := fun j =>
    Module.finite_of_finrank_pos (by
      rw [finrank_quotient_span_eq_natDegree, (p j).2.1.natDegree_pow]
      exact Nat.mul_pos (he j) (p j).2.2.natDegree_pos)
  have hr : ∀ i, ((aeval M (f : K[X])) ^ i).rank +
      (f : K[X]).natDegree * ∑ j ∈ univ.filter (fun j => p j = f), min (e j) i = n := by
    intro i
    classical
    have h := rank_aeval_add_finrank_quotient M ((f : K[X]) ^ i)
    rw [map_pow] at h
    refine Eq.trans ?_ h
    rw [finrank_quotient_range_lsmul_congr E, finrank_quotient_range_lsmul_pi]
    congr 1
    simp_rw [finrank_quotient_range_lsmul_quotient,
      finrank_quotient_span_pow_sup_span_pow (p _).2 f.2, ← Subtype.ext_iff]
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [mul_comm]
  unfold orbitType
  exact parts_ofMultiset_sum_replicate _ e (fun j _ => he j) _ hd
    (fun i => ((aeval M (f : K[X])) ^ i).rank) hr

/-! ### Regrouping a decomposition into cyclic modules -/

/-- Two families on finite types with the same multiset of values differ by an equivalence. -/
theorem exists_equiv_of_map_univ_eq {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (a : ι → α) (b : κ → α) (h : univ.val.map a = univ.val.map b) :
    ∃ σ : ι ≃ κ, ∀ i, b (σ i) = a i := by
  classical
  have hc : ∀ x, Fintype.card {i // a i = x} = Fintype.card {k // b k = x} := by
    intro x
    have := congrArg (Multiset.count x) h
    simp only [Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_def, Finset.card_def,
      Finset.filter_val, Finset.filter_val]
    simpa only [eq_comm] using this
  refine ⟨(Equiv.sigmaFiberEquiv a).symm.trans ((Equiv.sigmaCongrRight fun x =>
    Fintype.equivOfCardEq (hc x)).trans (Equiv.sigmaFiberEquiv b)), fun i => ?_⟩
  simp only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]
  exact (Fintype.equivOfCardEq (hc (a i)) ⟨i, rfl⟩).2

/-- If, for every `x`, the list `L x` enumerates the values `e j` over the fibre `q j = x`,
then the index type is equivalent to `Σ x, Fin (L x).length` compatibly with `q` and `e`. -/
theorem exists_equiv_sigma_fin_length {ι α : Type*} [Fintype ι] [DecidableEq α] (q : ι → α)
    (e : ι → ℕ) (L : α → List ℕ)
    (hL : ∀ x, (L x : Multiset ℕ) = (univ.filter (q · = x)).val.map e) :
    ∃ σ : ι ≃ Σ x, Fin (L x).length, ∀ j, (σ j).1 = q j ∧ (L (σ j).1).get (σ j).2 = e j := by
  have hfib : ∀ x, ∃ τ : {j // q j = x} ≃ Fin (L x).length, ∀ j, (L x).get (τ j) = e j := by
    intro x
    refine exists_equiv_of_map_univ_eq _ _ ?_
    rw [Fin.univ_val_map, List.ofFn_get, hL, ← Finset.subtype_map (p := (q · = x)) (s := univ),
      Finset.subtype_univ]
    simp [Finset.map_val, Multiset.map_map]
  choose τ hτ using hfib
  exact ⟨(Equiv.sigmaFiberEquiv q).symm.trans (Equiv.sigmaCongrRight τ),
    fun j => ⟨rfl, hτ (q j) ⟨j, rfl⟩⟩⟩

/-- Factors that are trivial may be dropped from a product. -/
theorem nonempty_linearEquiv_pi_subtype {R ι : Type*} [Semiring R] (Q : ι → Type*)
    [∀ i, AddCommMonoid (Q i)] [∀ i, Module R (Q i)] (P : ι → Prop)
    (h : ∀ i, ¬ P i → Subsingleton (Q i)) :
    Nonempty ((Π i, Q i) ≃ₗ[R] Π i : {i // P i}, Q i) := by
  classical
  exact ⟨{
    toFun := fun x i => x i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun y i => if hi : P i then y ⟨i, hi⟩ else 0
    left_inv := fun x => by
      funext i
      by_cases hi : P i
      · simp [hi]
      · exact (h i hi).allEq _ _
    right_inv := fun y => by
      funext i
      simp [i.2] }⟩

/-- `K[M]` is a finite product of cyclic modules `K[u]/(p_j^{e_j})` with `p_j ∈ I(K)` and
`e_j ≥ 1` (the structure theorem for finitely generated torsion modules over a PID). -/
theorem exists_linearEquiv_pi_quotient (M : Matrix (Fin n) (Fin n) K) :
    ∃ (k : ℕ) (p : Fin k → MonicIrreducible K) (e : Fin k → ℕ), (∀ j, 0 < e j) ∧
      Nonempty (Module.AEval' (Matrix.toLin' M) ≃ₗ[K[X]]
        Π j, K[X] ⧸ Ideal.span {(p j : K[X]) ^ e j}) := by
  classical
  have htors := Module.AEval.isTorsion_of_finiteDimensional K (Fin n → K) (Matrix.toLin' M)
  obtain ⟨ι, _, p', hp', e', ⟨E0⟩⟩ := Module.equiv_directSum_of_isTorsion htors
  let E1 := E0.trans (DirectSum.linearEquivFunOnFintype K[X] ι _)
  have hsub : ∀ i, e' i = 0 → Subsingleton (K[X] ⧸ K[X] ∙ p' i ^ e' i) := by
    intro i hi
    rw [hi, pow_zero, Submodule.Quotient.subsingleton_iff]
    exact (Submodule.span_singleton_eq_top_iff _ _).2 fun v => ⟨v, by simp⟩
  let E2 := (nonempty_linearEquiv_pi_subtype (R := K[X])
    (fun i => K[X] ⧸ K[X] ∙ p' i ^ e' i) (fun i => e' i ≠ 0)
    fun i hi => hsub i (not_not.mp hi)).some
  have hne : ∀ i, p' i ≠ 0 := fun i => (hp' i).ne_zero
  have hu : ∀ i, IsUnit (C (p' i).leadingCoeff⁻¹) := fun i =>
    Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero (leadingCoeff_ne_zero.2 (hne i))))
  let q : ι → MonicIrreducible K := fun i => ⟨p' i * C (p' i).leadingCoeff⁻¹,
    monic_mul_leadingCoeff_inv (hne i), (associated_mul_unit_right _ _ (hu i)).irreducible (hp' i)⟩
  have hspan : ∀ i, (K[X] ∙ p' i ^ e' i) = Ideal.span {(q i : K[X]) ^ e' i} := by
    intro i
    rw [Ideal.submodule_span_eq, Ideal.span_singleton_eq_span_singleton]
    exact (associated_mul_unit_right _ _ (hu i)).pow_pow
  let E3 := LinearEquiv.piCongrRight fun i : {i // e' i ≠ 0} =>
    Submodule.quotEquivOfEq _ _ (hspan i.1)
  let σ := Fintype.equivFin {i // e' i ≠ 0}
  let E4 := (LinearEquiv.piCongrLeft K[X] (fun i : {i // e' i ≠ 0} =>
    K[X] ⧸ Ideal.span {(q i.1 : K[X]) ^ e' i.1}) σ.symm).symm
  exact ⟨_, fun j => q (σ.symm j).1, fun j => e' (σ.symm j).1,
    fun j => Nat.pos_of_ne_zero (σ.symm j).2, ⟨E1.trans (E2.trans (E3.trans E4))⟩⟩

/-- (1.101): the `K[u]`-module `K[M]` (`K^n` with `u` acting as `M`) is the direct sum, over
`f ∈ I(K)` and the parts `λ_i` of `Φ_M(f)`, of the cyclic modules `K[u]/(f^{λ_i})`. -/
@[enumerative_combinatorics "lem_1_10_p90_module_decomp"]
theorem orbitType_moduleDecomposition (M : Matrix (Fin n) (Fin n) K) :
    Nonempty (Module.AEval' (Matrix.toLin' M) ≃ₗ[K[X]]
      DirectSum (Σ f : MonicIrreducible K, Fin (orbitType M f).2.parts.toList.length)
        fun p => K[X] ⧸ Ideal.span {(p.1 : K[X]) ^ (orbitType M p.1).2.parts.toList.get p.2}) := by
  classical
  obtain ⟨k, p, e, he, ⟨E⟩⟩ := exists_linearEquiv_pi_quotient M
  obtain ⟨σ, hσ⟩ := exists_equiv_sigma_fin_length p e
    (fun f => (orbitType M f).2.parts.toList)
    (fun f => by rw [Multiset.coe_toList, orbitType_parts_of_linearEquiv M p e he ⟨E⟩])
  let _ : Fintype (Σ f : MonicIrreducible K, Fin (orbitType M f).2.parts.toList.length) :=
    Fintype.ofEquiv _ σ
  let T : (Σ f : MonicIrreducible K, Fin (orbitType M f).2.parts.toList.length) → Type _ :=
    fun p => K[X] ⧸ Ideal.span {(p.1 : K[X]) ^ (orbitType M p.1).2.parts.toList.get p.2}
  exact ⟨E ≪≫ₗ LinearEquiv.piCongrRight (fun j => Submodule.quotEquivOfEq _ _ (by
      rw [(hσ j).2, (hσ j).1])) ≪≫ₗ
    LinearEquiv.piCongrLeft K[X] T σ ≪≫ₗ (DirectSum.linearEquivFunOnFintype K[X] _ T).symm⟩

/-! ### Auxiliary results for the orbit type -/

/-- Two elements of `Par` with the same parts are equal. -/
theorem par_ext_of_parts_eq {x y : Par} (h : x.2.parts = y.2.parts) : x = y := by
  obtain ⟨a, pa⟩ := x
  obtain ⟨b, pb⟩ := y
  have hab : a = b := by rw [← pa.parts_sum, ← pb.parts_sum]; exact congrArg _ h
  subst hab
  exact congrArg _ (Nat.Partition.ext h)

/-- Evaluating a polynomial at multiplication by `X` is multiplication by that polynomial. -/
theorem aeval_lsmul_X_apply {V : Type*} [AddCommGroup V] [Module K[X] V] [Module K V]
    [IsScalarTower K K[X] V] (q : K[X]) (v : V) :
    aeval ((LinearMap.lsmul K[X] V X).restrictScalars K) q v = q • v := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [add_smul, hp, hq]
  | monomial k a =>
    have hk : ∀ w : V,
        (((LinearMap.lsmul K[X] V X).restrictScalars K) ^ k) w = (X ^ k : K[X]) • w := by
      intro w
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_smul]; rfl
    rw [aeval_monomial, Module.End.mul_apply, hk, ← C_mul_X_pow_eq_monomial, mul_smul,
      Module.algebraMap_end_apply, ← Polynomial.algebraMap_eq, algebraMap_smul]

/-- The characteristic polynomial of multiplication by `X` on `K[X]/(g)`, `g` monic, is `g`. -/
theorem charpoly_lsmul_X_quotient {g : K[X]} (hg : g.Monic)
    [Module.Finite K (K[X] ⧸ Ideal.span {g})] :
    ((LinearMap.lsmul K[X] (K[X] ⧸ Ideal.span {g}) X).restrictScalars K).charpoly = g := by
  have hsmul : ∀ q r : K[X], q • (Ideal.Quotient.mk (Ideal.span {g}) r) =
      Ideal.Quotient.mk (Ideal.span {g}) (q * r) := by
    intro q r
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
  have hmin :
      minpoly K ((LinearMap.lsmul K[X] (K[X] ⧸ Ideal.span {g}) X).restrictScalars K) = g := by
    refine (minpoly.unique K _ hg ?_ ?_).symm
    · refine LinearMap.ext fun x => ?_
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [aeval_lsmul_X_apply, hsmul, LinearMap.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · intro q hq hq0
      have h1 := congrArg (fun F => F (Ideal.Quotient.mk (Ideal.span {g}) 1)) hq0
      simp only [aeval_lsmul_X_apply, hsmul, mul_one, LinearMap.zero_apply,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
      exact Polynomial.degree_le_of_dvd h1 hq.ne_zero
  have := Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (Algebra.IsIntegral.isIntegral _))
    (LinearMap.charpoly_monic _) (LinearMap.minpoly_dvd_charpoly
      ((LinearMap.lsmul K[X] (K[X] ⧸ Ideal.span {g}) X).restrictScalars K)) (by
        rw [LinearMap.charpoly_natDegree, finrank_quotient_span_eq_natDegree, hmin])
  rw [this, hmin]

/-- The characteristic polynomial of a product of endomorphisms over a finite index type is the
product of their characteristic polynomials. -/
theorem charpoly_pi : ∀ (ι : Type*) [Fintype ι] (Q : ι → Type*) [∀ i, AddCommGroup (Q i)]
    [∀ i, Module K (Q i)] [∀ i, Module.Finite K (Q i)] (f : ∀ i, Module.End K (Q i)),
    (LinearMap.pi fun i => f i ∘ₗ LinearMap.proj i).charpoly = ∏ i, (f i).charpoly := by
  intro ι _
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ (Q : ι → Type _)
    [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] [∀ i, Module.Finite K (Q i)]
    (f : ∀ i, Module.End K (Q i)),
    (LinearMap.pi fun i => f i ∘ₗ LinearMap.proj i).charpoly = ∏ i, (f i).charpoly) ?_ ?_ ?_ ι
  · intro α β _ e IH Q _ _ _ f
    let : Fintype α := Fintype.ofEquiv β e.symm
    have := IH (fun a => Q (e a)) (fun a => f (e a))
    rw [← Fintype.prod_equiv e (fun a => (f (e a)).charpoly) _ (fun _ => rfl), ← this,
      ← LinearEquiv.charpoly_conj (LinearEquiv.piCongrLeft K Q e).symm]
    congr 1
    ext y a : 2
    simp only [LinearEquiv.piCongrLeft, Equiv.symm_symm, LinearEquiv.symm_symm,
      LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.piCongrLeft'_apply, LinearMap.pi_apply, LinearMap.coe_proj, Function.eval,
      LinearEquiv.piCongrLeft'_symm_apply]
    have := Equiv.piCongrLeft'_symm_apply_apply Q e.symm y a
    simp only [Equiv.symm_symm] at this
    rw [this]
  · intro Q _ _ _ f
    rw [← LinearMap.charpoly_toMatrix _ (Module.Basis.empty _ : Module.Basis PEmpty.{1} K _)]
    simp
  · intro α _ IH Q _ _ _ f
    rw [Fintype.prod_option, ← IH (fun a => Q (some a)) (fun a => f (some a)),
      ← LinearMap.charpoly_prodMap, ← LinearEquiv.charpoly_conj (LinearEquiv.piOptionEquivProd K)]
    congr 1
/-- A `K[X]`-linear isomorphism `K[M] ≃ Π_j K[X]/(g_j)` (with `g_j` monic) gives
`charpoly M = ∏_j g_j`. -/
theorem charpoly_eq_prod_of_linearEquiv (M : Matrix (Fin n) (Fin n) K) {ι : Type*} [Fintype ι]
    (g : ι → K[X]) (hg : ∀ j, (g j).Monic)
    (E : Module.AEval' (Matrix.toLin' M) ≃ₗ[K[X]] Π j, K[X] ⧸ Ideal.span {g j}) :
    M.charpoly = ∏ j, g j := by
  have : ∀ j, Module.Finite K (K[X] ⧸ Ideal.span {g j}) := fun j => (hg j).finite_quotient
  let eK : (Fin n → K) ≃ₗ[K] Π j, K[X] ⧸ Ideal.span {g j} :=
    (Module.AEval'.of (Matrix.toLin' M)).trans (E.restrictScalars K)
  have hconj : eK.conj (Matrix.toLin' M) =
      LinearMap.pi fun j => ((LinearMap.lsmul K[X] (K[X] ⧸ Ideal.span {g j}) X).restrictScalars K)
        ∘ₗ LinearMap.proj j := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := eK.surjective v
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    simp only [eK, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
    rw [← Module.AEval'.X_smul_of, map_smul]
    rfl
  rw [← Matrix.charpoly_toLin', ← LinearEquiv.charpoly_conj eK, hconj, charpoly_pi]
  exact Finset.prod_congr rfl fun j _ => charpoly_lsmul_X_quotient (hg j)

/-- If `K[M] ≃ Π_j K[u]/(p_j^{e_j})`, then `|Φ_M(f)| = ∑_{p_j = f} e_j`. -/
theorem orbitType_fst_eq_sum_of_linearEquiv (M : Matrix (Fin n) (Fin n) K) {ι : Type*}
    [Fintype ι] [DecidableEq (MonicIrreducible K)] (p : ι → MonicIrreducible K) (e : ι → ℕ)
    (he : ∀ j, 0 < e j)
    (hM : Nonempty (Module.AEval' (Matrix.toLin' M) ≃ₗ[K[X]]
      Π j, K[X] ⧸ Ideal.span {(p j : K[X]) ^ e j}))
    (f : MonicIrreducible K) :
    (orbitType M f).1 = ∑ j ∈ univ.filter (fun j => p j = f), e j := by
  rw [← (orbitType M f).2.parts_sum, orbitType_parts_of_linearEquiv M p e he hM f,
    Finset.sum_map_val]

/-- The orbit type of `M` is finitely supported and satisfies `∑_f |Φ_M(f)| deg f = n`. -/
theorem orbitType_support_finite_and_finsum (M : Matrix (Fin n) (Fin n) K) :
    (Function.support fun f => (orbitType M f).1).Finite ∧
      ∑ᶠ f, (orbitType M f).1 * (f : K[X]).natDegree = n := by
  classical
  obtain ⟨k, p, e, he, ⟨E⟩⟩ := exists_linearEquiv_pi_quotient M
  have hfst := orbitType_fst_eq_sum_of_linearEquiv M p e he ⟨E⟩
  have hsupp : (Function.support fun f => (orbitType M f).1) ⊆ ↑(univ.image p) := by
    intro f hf
    rw [Function.mem_support, hfst] at hf
    obtain ⟨j, hj, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
    rw [Finset.mem_filter] at hj
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj.2⟩)
  refine ⟨(univ.image p).finite_toSet.subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s := univ.image p)
    (fun f hf => hsupp (Function.support_mul_subset_left _ _ hf))]
  simp_rw [hfst, Finset.sum_mul]
  have hcongr : ∀ x ∈ univ.image p,
      ∑ i ∈ univ.filter (fun j => p j = x), e i * (x : K[X]).natDegree =
        ∑ i ∈ univ.filter (fun j => p j = x), e i * (p i : K[X]).natDegree :=
    fun x _ => Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_fiberwise_of_maps_to (g := p)
    (fun j _ => Finset.mem_image_of_mem p (Finset.mem_univ j))
    (fun j => e j * (p j : K[X]).natDegree)]
  have : ∀ j, Module.Finite K (K[X] ⧸ Ideal.span {(p j : K[X]) ^ e j}) := fun j =>
    ((p j).2.1.pow _).finite_quotient
  have hfin := ((Module.AEval'.of (Matrix.toLin' M)).trans (E.restrictScalars K)).finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_pi_fintype] at hfin
  rw [hfin]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finrank_quotient_span_eq_natDegree, (p j).2.1.natDegree_pow]

/-- The characteristic polynomial is `det(zI - M) = ∏_{f ∈ I(K)} f(z)^{|Φ_M(f)|}`. -/
@[enumerative_combinatorics "lem_1_10_p90_charpoly"]
theorem charpoly_eq_finprod_orbitType (M : Matrix (Fin n) (Fin n) K) :
    M.charpoly = ∏ᶠ f : MonicIrreducible K, (f : K[X]) ^ (orbitType M f).1 := by
  classical
  obtain ⟨k, p, e, he, ⟨E⟩⟩ := exists_linearEquiv_pi_quotient M
  have hfst := orbitType_fst_eq_sum_of_linearEquiv M p e he ⟨E⟩
  rw [charpoly_eq_prod_of_linearEquiv M (fun j => (p j : K[X]) ^ e j)
    (fun j => (p j).2.1.pow _) E]
  rw [finprod_eq_prod_of_mulSupport_subset (s := univ.image p)]
  · simp_rw [hfst, ← Finset.prod_pow_eq_pow_sum]
    rw [← Finset.prod_fiberwise_of_maps_to (g := p) (t := univ.image p)
      (fun j _ => Finset.mem_image_of_mem p (Finset.mem_univ j))]
    refine Finset.prod_congr rfl fun f _ => Finset.prod_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
  · intro f hf
    by_contra hfn
    apply hf
    have : univ.filter (fun j => p j = f) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => hfn (Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_univ _, h⟩))
    simp [hfst, this]

/-- `M` and `N` are conjugate under `GL(n, K)` iff `K[M] ≅ K[N]` as `K[u]`-modules. -/
@[enumerative_combinatorics "lem_1_10_p90_conj_iff_module"]
theorem isConj_iff_nonempty_linearEquiv_aeval (M N : Matrix (Fin n) (Fin n) K) :
    IsConj M N ↔ Nonempty (Module.AEval' (Matrix.toLin' M) ≃ₗ[K[X]]
      Module.AEval' (Matrix.toLin' N)) := by
  constructor
  · rintro ⟨c, hc⟩
    let e : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
      LinearEquiv.ofLinearMap (Matrix.toLin' (c : Matrix _ _ K))
        (Matrix.toLin' (↑c⁻¹ : Matrix _ _ K))
        (by rw [← Matrix.toLin'_mul, c.mul_inv, Matrix.toLin'_one])
        (by rw [← Matrix.toLin'_mul, c.inv_mul, Matrix.toLin'_one])
    refine ⟨LinearEquiv.ofAEval (Matrix.toLin' M) (e.trans (Module.AEval'.of (Matrix.toLin' N))) ?_⟩
    intro m
    have hc' : (c : Matrix (Fin n) (Fin n) K) * M = N * (c : Matrix (Fin n) (Fin n) K) := hc
    simp only [LinearEquiv.trans_apply, Module.AEval'.X_smul_of, Module.End.smul_def]
    congr 1
    simp only [e, LinearEquiv.coe_ofLinearMap, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hc']
  · rintro ⟨E⟩
    let e : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
      ((Module.AEval'.of (Matrix.toLin' M)).trans (E.restrictScalars K)).trans
        (Module.AEval'.of (Matrix.toLin' N)).symm
    have key : ∀ m, e (Matrix.toLin' M m) = Matrix.toLin' N (e m) := by
      intro m
      simp only [e, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
      rw [← Module.AEval'.X_smul_of, map_smul, Module.AEval'.of_symm_X_smul]
    refine ⟨⟨LinearMap.toMatrix' (e : (Fin n → K) →ₗ[K] (Fin n → K)),
      LinearMap.toMatrix' (e.symm : (Fin n → K) →ₗ[K] (Fin n → K)), ?_, ?_⟩, ?_⟩
    · rw [← LinearMap.toMatrix'_comp]
      convert LinearMap.toMatrix'_id
      ext
      simp
    · rw [← LinearMap.toMatrix'_comp]
      convert LinearMap.toMatrix'_id
      ext
      simp
    · apply Matrix.toLin'.injective
      change Matrix.toLin' (_ * M) = Matrix.toLin' (N * _)
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
      exact LinearMap.ext key

/-- `M` and `N` are conjugate under `GL(n, K)` iff they have the same orbit type. -/
@[enumerative_combinatorics "lem_1_10_p90_conj_iff"]
theorem isConj_iff_orbitType_eq (M N : Matrix (Fin n) (Fin n) K) :
    IsConj M N ↔ orbitType M = orbitType N := by
  classical
  constructor
  · intro h
    obtain ⟨E'⟩ := (isConj_iff_nonempty_linearEquiv_aeval M N).1 h
    obtain ⟨k, p, e, he, ⟨E⟩⟩ := exists_linearEquiv_pi_quotient M
    funext f
    apply par_ext_of_parts_eq
    rw [orbitType_parts_of_linearEquiv M p e he ⟨E⟩ f,
      orbitType_parts_of_linearEquiv N p e he ⟨E'.symm.trans E⟩ f]
  · intro h
    obtain ⟨E1⟩ := orbitType_moduleDecomposition M
    obtain ⟨E2⟩ := orbitType_moduleDecomposition N
    rw [← h] at E2
    exact (isConj_iff_nonempty_linearEquiv_aeval M N).2 ⟨E1.trans E2.symm⟩

/-- Every finitely supported `Φ : I(K) → Par` with `∑_f |Φ(f)| deg f = n` is the orbit type of
some `M ∈ Mat(n, K)`. -/
@[enumerative_combinatorics "lem_1_10_p91_orbit_type_surj"]
theorem exists_orbitType_eq (Φ : MonicIrreducible K → Par)
    (hΦ : (Function.support fun f => (Φ f).1).Finite)
    (hn : ∑ᶠ f, (Φ f).1 * (f : K[X]).natDegree = n) :
    ∃ M : Matrix (Fin n) (Fin n) K, orbitType M = Φ := by
  classical
  let S := hΦ.toFinset
  let ι := Σ f : S, Fin (Φ f.1).2.parts.toList.length
  let p : ι → MonicIrreducible K := fun j => j.1.1
  let e : ι → ℕ := fun j => (Φ j.1.1).2.parts.toList.get j.2
  have he : ∀ j, 0 < e j := fun j =>
    (Φ j.1.1).2.parts_pos (Multiset.mem_toList.1 (List.get_mem _ _))
  have : ∀ j, Module.Finite K (K[X] ⧸ Ideal.span {(p j : K[X]) ^ e j}) := fun j =>
    ((p j).2.1.pow _).finite_quotient
  have hdim : Module.finrank K (Π j, K[X] ⧸ Ideal.span {(p j : K[X]) ^ e j}) = n := by
    rw [Module.finrank_pi_fintype]
    simp_rw [finrank_quotient_span_eq_natDegree]
    rw [Fintype.sum_sigma, ← hn, finsum_eq_sum_of_support_subset _ (s := S)
      (fun f hf => by simpa [S] using Function.support_mul_subset_left _ _ hf),
      ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp_rw [p, e, (f.1.2.1).natDegree_pow, ← Finset.sum_mul]
    congr 1
    rw [← List.sum_ofFn, List.ofFn_get, Multiset.sum_toList, Nat.Partition.parts_sum]
  let V := Π j, K[X] ⧸ Ideal.span {(p j : K[X]) ^ e j}
  let b := Module.finBasisOfFinrankEq K V hdim
  let φ : Module.End K V := (LinearMap.lsmul K[X] V X).restrictScalars K
  let M := LinearMap.toMatrix' (b.equivFun.conj φ)
  have E : Module.AEval' (Matrix.toLin' M) ≃ₗ[K[X]] V := by
    refine LinearEquiv.ofAEval _ b.equivFun.symm fun m => ?_
    simp only [M, Matrix.toLin'_toMatrix', Module.End.smul_def, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨M, funext fun f => par_ext_of_parts_eq ?_⟩
  rw [orbitType_parts_of_linearEquiv M p e he ⟨E⟩ f]
  by_cases hf : f ∈ S
  · have hfil : univ.filter (fun j => p j = f) =
        (univ : Finset (Fin (Φ f).2.parts.toList.length)).map
          (Function.Embedding.sigmaMk (β := fun g : S => Fin (Φ g.1).2.parts.toList.length)
            ⟨f, hf⟩) := by
      ext ⟨⟨g, hg⟩, k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        p]
      constructor
      · rintro rfl
        exact ⟨k, rfl⟩
      · rintro ⟨a, h⟩
        exact (congrArg (fun x : ι => x.1.1) h).symm
    rw [hfil, Finset.map_val, Multiset.map_map]
    change Multiset.map (fun k => (Φ f).2.parts.toList.get k) univ.val = _
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  · have hfil : univ.filter (fun j => p j = f) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      exact hf (by rw [← h]; exact j.1.2)
    rw [hfil, Finset.empty_val, Multiset.map_zero,
      parts_eq_zero_of_fst_eq_zero (by simpa [S] using hf)]

end OrbitType

section FiniteField

variable (F : Type*) [Field F] [Fintype F]

/-- `β(n, q)`: the number of monic irreducible polynomials of degree `n` over `F_q`. -/
@[enumerative_combinatorics "def_1_10_p91_irreducible_count"]
noncomputable def numMonicIrreducible (n : ℕ) : ℕ :=
  Set.ncard {f : F[X] | f.Monic ∧ Irreducible f ∧ f.natDegree = n}

/-- The normalized factors of `X ^ q ^ n - X` are the monic irreducible polynomials of degree
dividing `n`. -/
theorem mem_normalizedFactors_X_pow_card_pow_sub_X_iff [DecidableEq F] {n : ℕ} (hn : n ≠ 0)
    (f : F[X]) :
    f ∈ UniqueFactorizationMonoid.normalizedFactors (X ^ Fintype.card F ^ n - X : F[X]) ↔
      f.Monic ∧ Irreducible f ∧ f.natDegree ∣ n := by
  rw [Polynomial.mem_normalizedFactors_iff
    (FiniteField.X_pow_card_pow_sub_X_ne_zero F hn Fintype.one_lt_card)]
  constructor
  · rintro ⟨hi, hm, hd⟩
    refine ⟨hm, hi, ?_⟩
    rwa [hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, Nat.card_eq_fintype_card]
  · rintro ⟨hm, hi, hd⟩
    refine ⟨hi, hm, ?_⟩
    rwa [hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, Nat.card_eq_fintype_card] at hd

/-- `∑_{d ∣ n} d β(d, q) = q^n` for `n ≥ 1`: comparing degrees in the factorization of
`z^{q^n} - z`. -/
@[enumerative_combinatorics "lem_1_10_p91_sum_divisors"]
theorem sum_divisors_mul_numMonicIrreducible {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d * numMonicIrreducible F d = Fintype.card F ^ n := by
  classical
  set q := Fintype.card F with hq
  have hq1 : 1 < q := Fintype.one_lt_card
  set P : F[X] := X ^ q ^ n - X with hP
  have hPdeg : P.natDegree = q ^ n := FiniteField.X_pow_card_pow_sub_X_natDegree_eq F hn.ne' hq1
  have hPmonic : P.Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast Nat.one_lt_pow hn.ne' hq1
  have hP0 : P ≠ 0 := hPmonic.ne_zero
  have hchar : ringChar F ∣ q ^ n :=
    dvd_pow ((CharP.cast_eq_zero_iff F (ringChar F) q).mp (FiniteField.cast_card_eq_zero F))
      hn.ne'
  have hsep : P.Separable := galois_poly_separable (ringChar F) (q ^ n) hchar
  have hnd : (UniqueFactorizationMonoid.normalizedFactors P).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hP0).mp hsep.squarefree
  set S := (UniqueFactorizationMonoid.normalizedFactors P).toFinset with hS
  have hmem : ∀ f, f ∈ S ↔ f.Monic ∧ Irreducible f ∧ f.natDegree ∣ n := fun f =>
    Multiset.mem_toFinset.trans (mem_normalizedFactors_X_pow_card_pow_sub_X_iff F hn.ne' f)
  have hmonics : ∀ f ∈ UniqueFactorizationMonoid.normalizedFactors P, f.Monic :=
    fun f hf => ((Polynomial.mem_normalizedFactors_iff hP0).mp hf).2.1
  have hprod : (UniqueFactorizationMonoid.normalizedFactors P).prod = P :=
    eq_of_monic_of_associated
      (by simpa using monic_multiset_prod_of_monic _ id hmonics) hPmonic
      (UniqueFactorizationMonoid.prod_normalizedFactors hP0)
  have hdegsum : ∑ f ∈ S, f.natDegree = q ^ n := by
    rw [← hPdeg, ← hprod, natDegree_multiset_prod_of_monic _ hmonics, hS,
      Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hnd.dedup]
  rw [← hdegsum, ← Finset.sum_fiberwise_of_maps_to (g := natDegree) (t := n.divisors)
    (fun f hf => Nat.mem_divisors.mpr ⟨((hmem f).mp hf).2.2, hn.ne'⟩)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  rw [Finset.sum_congr rfl (fun f hf => (Finset.mem_filter.mp hf).2), Finset.sum_const,
    smul_eq_mul, mul_comm]
  congr 1
  rw [numMonicIrreducible, ← Set.ncard_coe_finset]
  congr 1
  ext f
  simp only [Finset.coe_filter, Set.mem_ofPred_eq]
  rw [hmem]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2, h3 ▸ hdn⟩, h3⟩, fun ⟨⟨h1, h2, _⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- (1.103): `β(n, q) = (1/n) ∑_{d ∣ n} μ(d) q^{n/d}`. -/
@[enumerative_combinatorics "lem_1_10_p91_necklace"]
theorem numMonicIrreducible_eq {n : ℕ} (hn : 0 < n) :
    (numMonicIrreducible F n : ℚ) =
      (1 / n : ℚ) * ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℚ) *
        (Fintype.card F : ℚ) ^ (n / d) := by
  have key := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq
    (f := fun d => ((d * numMonicIrreducible F d : ℕ) : ℚ))
    (g := fun n => (Fintype.card F : ℚ) ^ n)).mp (fun m hm => by
      rw [← Nat.cast_sum, sum_divisors_mul_numMonicIrreducible F hm]; push_cast; rfl) n hn
  simp only [zsmul_eq_mul] at key
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (ArithmeticFunction.moebius a : ℚ) *
    (Fintype.card F : ℚ) ^ b)] at key
  rw [key]
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp

omit [Fintype F] in
/-- `ω(n, q)` is the number of functions `Φ : I(q) → Par` satisfying (1.102),
`∑_f |Φ(f)| deg f = n`. -/
@[enumerative_combinatorics "lem_1_10_p91_card_orbits_eq_types"]
theorem numConjClasses_eq_card_types [Finite F] (n : ℕ) :
    numConjClasses F n = Nat.card {Φ : MonicIrreducible F → Par //
      (Function.support fun f => (Φ f).1).Finite ∧
        ∑ᶠ f, (Φ f).1 * (f : F[X]).natDegree = n} := by
  classical
  unfold numConjClasses
  apply Nat.card_congr
  refine Equiv.ofBijective (fun c => ⟨orbitType c.exists_rep.choose,
    orbitType_support_finite_and_finsum _⟩) ⟨?_, ?_⟩
  · intro c d hcd
    rw [← c.exists_rep.choose_spec, ← d.exists_rep.choose_spec,
      ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_orbitType_eq]
    exact congrArg Subtype.val hcd
  · rintro ⟨Φ, hΦ1, hΦ2⟩
    obtain ⟨M, hM⟩ := exists_orbitType_eq Φ hΦ1 hΦ2
    refine ⟨ConjClasses.mk M, Subtype.ext ?_⟩
    change orbitType _ = Φ
    rw [← hM, ← isConj_iff_orbitType_eq, ← ConjClasses.mk_eq_mk_iff_isConj]
    exact (ConjClasses.mk M).exists_rep.choose_spec

/-- `ω(n, q) = ∑_{λ ⊢ n} q^{ℓ(λ)}`. -/
theorem numConjClasses_eq_sum_partitions (n : ℕ) :
    numConjClasses F n = ∑ p : n.Partition, Fintype.card F ^ Multiset.card p.parts :=
  (numConjClasses_eq_card_types F n).trans (card_orbitTypes_eq_sum_partitions F n)

open PowerSeries.WithPiTopology in
/-- Proposition 1.10.2, generating function: `∑_n ω(n, q) x^n = ∏_{j ≥ 1} (1 - q x^j)^{-1}`. -/
@[enumerative_combinatorics "prop_1_10_2b"]
theorem hasProd_numConjClasses :
    HasProd (fun j : ℕ =>
        (1 - PowerSeries.C (Fintype.card F : ℚ) * PowerSeries.X ^ (j + 1))⁻¹)
      (PowerSeries.mk fun n => (numConjClasses F n : ℚ)) := by
  have hmk : (PowerSeries.mk fun n => (numConjClasses F n : ℚ)) =
      PowerSeries.mk fun n => ∑ p : n.Partition, (Fintype.card F : ℚ) ^ Multiset.card p.parts := by
    ext n
    simp [numConjClasses_eq_sum_partitions]
  rw [hmk]
  exact hasProd_inv_one_sub_C_mul_X_pow (K := ℚ) _

/-- Proposition 1.10.2: `ω(n, q) = ∑_j p_j(n) q^j`. -/
@[enumerative_combinatorics "prop_1_10_2a"]
theorem numConjClasses_eq_sum (n : ℕ) :
    numConjClasses F n = ∑ j ∈ range (n + 1), numPartitionsParts n j * Fintype.card F ^ j := by
  rw [numConjClasses_eq_sum_partitions, ← Finset.sum_fiberwise_of_maps_to
    (g := fun p : n.Partition => Multiset.card p.parts) (t := range (n + 1))]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const,
      smul_eq_mul, numPartitionsParts]
  · intro p _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc Multiset.card p.parts = (p.parts.map fun _ => 1).sum := by simp
      _ ≤ (p.parts.map id).sum :=
          Multiset.sum_map_le_sum_map _ _ (fun x hx => p.parts_pos hx)
      _ = n := by rw [Multiset.map_id, p.parts_sum]

end FiniteField

end EnumerativeCombinatorics
