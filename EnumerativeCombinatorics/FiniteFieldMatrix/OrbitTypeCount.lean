/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Counting orbit types over a finite field

Let `F` be a finite field with `q` elements and let `I` be the set of monic irreducible
polynomials over `F`. A function `Φ : I → Par` with finite support and
`∑_f |Φ(f)| deg f = n` is determined by the monic polynomials
`g_i = ∏_f f^{m_i(Φ(f))}` (`m_i` the number of parts equal to `i`), which satisfy
`∑_i i deg g_i = n`; conversely every such family of monic polynomials arises. Since there are
`q^k` monic polynomials of degree `k`, the number of such `Φ` is `∑_{λ ⊢ n} q^{ℓ(λ)}`.

## Main results

* `card_monic_natDegree_eq`: there are `q^k` monic polynomials of degree `k` over `F`.
* `multisetMonicIrreducibleEquiv`: unique factorization, as a bijection between multisets of
  monic irreducible polynomials of total degree `k` and monic polynomials of degree `k`.
* `card_orbitTypes_eq_sum_partitions`: the number of finitely supported `Φ : I → Par` with
  `∑_f |Φ(f)| deg f = n` is `∑_{λ ⊢ n} q^{ℓ(λ)}`.
* `hasProd_inv_one_sub_C_mul_X_pow`: `∏_{j ≥ 1} (1 - a x^j)^{-1} = ∑_n ∑_{λ ⊢ n} a^{ℓ(λ)} x^n`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2011], Section 1.10.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

section Monic

variable (F : Type*) [Field F]

/-- There are `q^k` monic polynomials of degree `k` over a field with `q` elements. -/
theorem card_monic_natDegree_eq [Fintype F] (k : ℕ) :
    Nat.card {g : F[X] // g.Monic ∧ g.natDegree = k} = Fintype.card F ^ k := by
  rw [Nat.card_congr ((monicEquivDegreeLT k).trans (degreeLTEquiv F k).toEquiv),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- Unique factorization of monic polynomials: multisets of monic irreducible polynomials of
total degree `k` correspond to monic polynomials of degree `k`, by taking the product. -/
noncomputable def multisetMonicIrreducibleEquiv (k : ℕ) :
    {s : Multiset {f : F[X] // f.Monic ∧ Irreducible f} //
        (s.map fun f => f.1.natDegree).sum = k} ≃
      {g : F[X] // g.Monic ∧ g.natDegree = k} := by
  classical
  have hmem : ∀ (s : Multiset {f : F[X] // f.Monic ∧ Irreducible f}),
      ∀ f ∈ s.map Subtype.val, f.Monic ∧ Irreducible f := by
    intro s f hf
    obtain ⟨f', -, rfl⟩ := Multiset.mem_map.mp hf
    exact f'.2
  have hmon : ∀ s : Multiset {f : F[X] // f.Monic ∧ Irreducible f},
      (s.map Subtype.val).prod.Monic := by
    intro s
    simpa using monic_multiset_prod_of_monic (s.map Subtype.val) id (fun f hf => (hmem s f hf).1)
  have hdeg : ∀ s : Multiset {f : F[X] // f.Monic ∧ Irreducible f},
      (s.map Subtype.val).prod.natDegree = (s.map fun f => f.1.natDegree).sum := by
    intro s
    rw [natDegree_multiset_prod_of_monic _ (fun f hf => (hmem s f hf).1), Multiset.map_map]
    rfl
  have hfac : ∀ {g : F[X]}, g ≠ 0 → ∀ f ∈ UniqueFactorizationMonoid.normalizedFactors g,
      f.Monic ∧ Irreducible f := by
    intro g hg f hf
    obtain ⟨h₁, h₂, -⟩ := (Polynomial.mem_normalizedFactors_iff hg).mp hf
    exact ⟨h₂, h₁⟩
  have hval : ∀ {g : F[X]} (hg : g ≠ 0),
      ((UniqueFactorizationMonoid.normalizedFactors g).pmap
        (fun f hf => (⟨f, hf⟩ : {f : F[X] // f.Monic ∧ Irreducible f})) (hfac hg)).map
          Subtype.val = UniqueFactorizationMonoid.normalizedFactors g := by
    intro g hg
    rw [Multiset.map_pmap, Multiset.pmap_eq_map, Multiset.map_id']
  have hprod : ∀ {g : F[X]}, g.Monic →
      (UniqueFactorizationMonoid.normalizedFactors g).prod = g := fun hg =>
    eq_of_monic_of_associated
      (by simpa using monic_multiset_prod_of_monic _ id (fun f hf => (hfac hg.ne_zero f hf).1)) hg
      (UniqueFactorizationMonoid.prod_normalizedFactors hg.ne_zero)
  exact
  { toFun := fun s => ⟨(s.1.map Subtype.val).prod, hmon s.1, (hdeg s.1).trans s.2⟩
    invFun := fun g => ⟨(UniqueFactorizationMonoid.normalizedFactors g.1).pmap
        (fun f hf => ⟨f, hf⟩) (hfac g.2.1.ne_zero), by
      rw [← hdeg, hval g.2.1.ne_zero, hprod g.2.1]
      exact g.2.2⟩
    left_inv := fun s => by
      apply Subtype.ext
      apply Multiset.map_injective Subtype.val_injective
      simp only
      rw [hval (hmon s.1).ne_zero, UniqueFactorizationMonoid.normalizedFactors_prod_eq _
        (fun a ha => (hmem s.1 a ha).2),
        Multiset.map_congr rfl (fun f hf => (hmem s.1 f hf).1.normalize_eq_self), Multiset.map_id']
    right_inv := fun g => by
      apply Subtype.ext
      simp only
      rw [hval g.2.1.ne_zero, hprod g.2.1] }

/-- There are `q^k` multisets of monic irreducible polynomials of total degree `k`. -/
theorem card_multiset_monicIrreducible [Fintype F] (k : ℕ) :
    Nat.card {s : Multiset {f : F[X] // f.Monic ∧ Irreducible f} //
        (s.map fun f => f.1.natDegree).sum = k} = Fintype.card F ^ k := by
  rw [Nat.card_congr (multisetMonicIrreducibleEquiv F k), card_monic_natDegree_eq]

/-- Over a finite field there are finitely many multisets of monic irreducible polynomials of
total degree `k`. -/
instance [Finite F] (k : ℕ) :
    Finite {s : Multiset {f : F[X] // f.Monic ∧ Irreducible f} //
        (s.map fun f => f.1.natDegree).sum = k} := by
  have : Fintype F := Fintype.ofFinite F
  refine Nat.finite_of_card_ne_zero ?_
  rw [card_multiset_monicIrreducible]
  exact pow_ne_zero _ Fintype.card_ne_zero

end Monic

section Multiplicities

/-- The multiset `{1^{d_1}, 2^{d_2}, …, n^{d_n}}` has `d_j` elements equal to `j`. -/
theorem count_sum_replicate {n : ℕ} (d : Fin n → ℕ) (j : Fin n) :
    (∑ i : Fin n, Multiset.replicate (d i) ((i : ℕ) + 1)).count ((j : ℕ) + 1) = d j := by
  rw [Multiset.count_sum', Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [Multiset.count_replicate, if_neg]
    exact fun h => hij (Fin.ext (by omega))
  · simp

/-- A multiset of integers in `[1, n]` is `{1^{m_1}, …, n^{m_n}}`, `m_i` the multiplicity
of `i`. -/
theorem sum_replicate_count {n : ℕ} (m : Multiset ℕ) (hm : ∀ x ∈ m, 0 < x ∧ x ≤ n) :
    ∑ i : Fin n, Multiset.replicate (m.count ((i : ℕ) + 1)) ((i : ℕ) + 1) = m := by
  classical
  ext a
  rw [Multiset.count_sum']
  have hterm : ∀ i : Fin n, (Multiset.replicate (m.count ((i : ℕ) + 1)) ((i : ℕ) + 1)).count a =
      if (i : ℕ) + 1 = a then m.count a else 0 := by
    intro i
    rw [Multiset.count_replicate]
    split_ifs with h
    · rw [h]
    · rfl
  simp only [hterm]
  by_cases ha : a ∈ m
  · obtain ⟨ha0, han⟩ := hm a ha
    rw [Finset.sum_eq_single ⟨a - 1, by omega⟩]
    · simp only
      rw [if_pos (by omega)]
    · intro i _ hi
      rw [if_neg]
      exact fun h => hi (Fin.ext (show (i : ℕ) = a - 1 by omega))
    · simp
  · rw [Multiset.count_eq_zero.mpr ha]
    simp

/-- For a multiset `m` of integers in `[1, n]`, `∑_{i=1}^n i m_i` is the sum of `m`, where `m_i`
is the multiplicity of `i`. -/
theorem sum_count_mul_eq_sum {n : ℕ} (m : Multiset ℕ) (hm : ∀ x ∈ m, 0 < x ∧ x ≤ n) :
    ∑ i : Fin n, ((i : ℕ) + 1) * m.count ((i : ℕ) + 1) = m.sum := by
  conv_rhs => rw [← sum_replicate_count m hm]
  simp [Multiset.sum_sum, mul_comm]

/-- For a multiset `m` of integers in `[1, n]`, `∑_{i=1}^n m_i` is the cardinality of `m`, where
`m_i` is the multiplicity of `i`. -/
theorem sum_count_eq_card {n : ℕ} (m : Multiset ℕ) (hm : ∀ x ∈ m, 0 < x ∧ x ≤ n) :
    ∑ i : Fin n, m.count ((i : ℕ) + 1) = Multiset.card m := by
  conv_rhs => rw [← sum_replicate_count m hm]
  simp

/-- The sum of `g` over the multiset containing each `f ∈ S` with multiplicity `k f` is
`∑_{f ∈ S} k f * g f`. -/
theorem sum_map_sum_replicate {α : Type*} (S : Finset α) (k : α → ℕ) (g : α → ℕ) :
    ((∑ f ∈ S, Multiset.replicate (k f) f).map g).sum = ∑ f ∈ S, k f * g f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [Finset.sum_insert ha, ih]

/-- The partition of `n` with `d_i` parts equal to `i`, when `∑ i d_i = n`. -/
def partitionOfMultiplicities {n : ℕ} (d : Fin n → ℕ)
    (h : ∑ i : Fin n, ((i : ℕ) + 1) * d i = n) : n.Partition where
  parts := ∑ i : Fin n, Multiset.replicate (d i) ((i : ℕ) + 1)
  parts_pos := by
    intro x hx
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hx
    rw [Multiset.eq_of_mem_replicate hi]
    omega
  parts_sum := by
    refine Eq.trans ?_ h
    simp [Multiset.sum_sum, mul_comm]

/-- Every part of a partition of `n` lies in `[1, n]`. -/
theorem pos_and_le_of_mem_parts {n : ℕ} (p : n.Partition) {x : ℕ} (hx : x ∈ p.parts) :
    0 < x ∧ x ≤ n :=
  ⟨p.parts_pos hx, Nat.Partition.le_of_mem_parts hx⟩

end Multiplicities

section OrbitTypes

variable {F : Type*} [Field F]

/-- A pair `⟨m, λ⟩` with `λ ⊢ m` is determined by the parts of `λ`. -/
theorem sigma_partition_ext {a b : Σ m : ℕ, m.Partition} (h : a.2.parts = b.2.parts) : a = b := by
  obtain ⟨m, p⟩ := a
  obtain ⟨m', p'⟩ := b
  obtain rfl : m = m' := by rw [← p.parts_sum, ← p'.parts_sum, h]
  exact congrArg _ (Nat.Partition.ext h)

/-- A partition of `0` has no parts. -/
theorem parts_eq_zero_of_fst_eq_zero {a : Σ m : ℕ, m.Partition} (h : a.1 = 0) :
    a.2.parts = 0 :=
  Multiset.eq_zero_of_forall_notMem fun x hx => by
    have := pos_and_le_of_mem_parts a.2 hx
    omega

open Classical in
/-- The multiset of `f ∈ S`, each with multiplicity the number of parts of `Φ(f)` equal to
`i`. -/
noncomputable def typeLayer (Φ : {f : F[X] // f.Monic ∧ Irreducible f} → Σ m : ℕ, m.Partition)
    (S : Finset {f : F[X] // f.Monic ∧ Irreducible f}) (i : ℕ) :
    Multiset {f : F[X] // f.Monic ∧ Irreducible f} :=
  ∑ f ∈ S, Multiset.replicate ((Φ f).2.parts.count i) f

open Classical in
/-- If `Φ(f) = ∅` for `f ∉ S`, then the multiplicity of `f` in `typeLayer Φ S i` is the number
of parts of `Φ(f)` equal to `i`. -/
theorem count_typeLayer (Φ : {f : F[X] // f.Monic ∧ Irreducible f} → Σ m : ℕ, m.Partition)
    (S : Finset {f : F[X] // f.Monic ∧ Irreducible f}) (hS : ∀ f ∉ S, (Φ f).1 = 0) (i : ℕ)
    (f : {f : F[X] // f.Monic ∧ Irreducible f}) :
    (typeLayer Φ S i).count f = (Φ f).2.parts.count i := by
  rw [typeLayer, Multiset.count_sum']
  simp_rw [Multiset.count_replicate]
  rw [Finset.sum_ite_eq']
  split_ifs with hf
  · rfl
  · rw [parts_eq_zero_of_fst_eq_zero (hS f hf)]
    simp

open Classical in
/-- The total degree of `typeLayer Φ S i` is `∑_{f ∈ S} m_i(Φ(f)) deg f`. -/
theorem natDegree_sum_typeLayer
    (Φ : {f : F[X] // f.Monic ∧ Irreducible f} → Σ m : ℕ, m.Partition)
    (S : Finset {f : F[X] // f.Monic ∧ Irreducible f}) (i : ℕ) :
    ((typeLayer Φ S i).map fun f => f.1.natDegree).sum =
      ∑ f ∈ S, (Φ f).2.parts.count i * f.1.natDegree :=
  sum_map_sum_replicate _ _ _

open Classical in
/-- The function `I → Par` whose value at `f` has `count f (c i)` parts equal to `i + 1`. -/
noncomputable def typeOfLayers {n : ℕ}
    (c : Fin n → Multiset {f : F[X] // f.Monic ∧ Irreducible f})
    (f : {f : F[X] // f.Monic ∧ Irreducible f}) : Σ m : ℕ, m.Partition :=
  ⟨_, Nat.Partition.ofMultiset (∑ i : Fin n, Multiset.replicate ((c i).count f) ((i : ℕ) + 1))⟩

open Classical in
/-- The parts of `typeOfLayers c f` are `i + 1` with multiplicity `count f (c i)`. -/
theorem typeOfLayers_parts {n : ℕ}
    (c : Fin n → Multiset {f : F[X] // f.Monic ∧ Irreducible f})
    (f : {f : F[X] // f.Monic ∧ Irreducible f}) :
    (typeOfLayers c f).2.parts = ∑ i : Fin n, Multiset.replicate ((c i).count f) ((i : ℕ) + 1) := by
  simp only [typeOfLayers, Nat.Partition.ofMultiset, Nat.Partition.ofSums]
  apply Multiset.filter_eq_self.mpr
  intro x hx
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hx
  rw [Multiset.eq_of_mem_replicate hi]
  omega

open Classical in
/-- The partition `typeOfLayers c f` is of `∑_i (i + 1) count f (c i)`. -/
theorem typeOfLayers_fst {n : ℕ}
    (c : Fin n → Multiset {f : F[X] // f.Monic ∧ Irreducible f})
    (f : {f : F[X] // f.Monic ∧ Irreducible f}) :
    (typeOfLayers c f).1 = ∑ i : Fin n, ((i : ℕ) + 1) * (c i).count f := by
  rw [← (typeOfLayers c f).2.parts_sum, typeOfLayers_parts]
  simp [Multiset.sum_sum, mul_comm]

variable (F) in
/-- The finitely supported `Φ : I → Par` with `∑_f |Φ(f)| deg f = n`. -/
abbrev OrbitTypes (n : ℕ) :=
  {Φ : {f : F[X] // f.Monic ∧ Irreducible f} → Σ m : ℕ, m.Partition //
    (Function.support fun f => (Φ f).1).Finite ∧ ∑ᶠ f, (Φ f).1 * f.1.natDegree = n}

variable (F) in
/-- Families `(c_1, …, c_n)` of multisets of monic irreducible polynomials with
`∑_i i deg c_i = n`. -/
abbrev OrbitLayers (n : ℕ) :=
  {c : Fin n → Multiset {f : F[X] // f.Monic ∧ Irreducible f} //
    ∑ i : Fin n, ((i : ℕ) + 1) * ((c i).map fun f => f.1.natDegree).sum = n}

open Classical in
/-- The (finite) set of `f` with `Φ(f) ≠ ∅`. -/
noncomputable def OrbitTypes.supp {n : ℕ} (Φ : OrbitTypes F n) :
    Finset {f : F[X] // f.Monic ∧ Irreducible f} :=
  Φ.2.1.toFinset

open Classical in
/-- Outside `Φ.supp`, `Φ(f)` is a partition of `0`. -/
theorem OrbitTypes.fst_eq_zero_of_notMem_supp {n : ℕ} (Φ : OrbitTypes F n)
    (f : {f : F[X] // f.Monic ∧ Irreducible f}) (hf : f ∉ Φ.supp) :
    (Φ.1 f).1 = 0 := by
  simpa [OrbitTypes.supp] using hf

/-- For `Φ` of total degree `n`, every part of every `Φ(f)` lies in `[1, n]`. -/
theorem OrbitTypes.pos_and_le_of_mem_parts {n : ℕ} (Φ : OrbitTypes F n)
    (f : {f : F[X] // f.Monic ∧ Irreducible f}) {x : ℕ}
    (hx : x ∈ (Φ.1 f).2.parts) : 0 < x ∧ x ≤ n := by
  refine ⟨(Φ.1 f).2.parts_pos hx, ?_⟩
  calc x ≤ (Φ.1 f).1 := Nat.Partition.le_of_mem_parts hx
    _ ≤ (Φ.1 f).1 * f.1.natDegree := Nat.le_mul_of_pos_right _ f.2.2.natDegree_pos
    _ ≤ ∑ᶠ f, (Φ.1 f).1 * f.1.natDegree :=
        single_le_finsum (f := fun f => (Φ.1 f).1 * f.1.natDegree) f
          (Φ.2.1.subset (Function.support_mul_subset_left _ _)) (fun _ => Nat.zero_le _)
    _ = n := Φ.2.2

open Classical in
/-- Orbit types of total degree `n` correspond to families of multisets of monic irreducible
polynomials `(c_1, …, c_n)` with `∑_i i deg c_i = n`: `f` has multiplicity `m_i(Φ(f))` in
`c_i`. -/
noncomputable def orbitTypesEquivLayers (n : ℕ) : OrbitTypes F n ≃ OrbitLayers F n where
  toFun Φ := ⟨fun i => typeLayer Φ.1 Φ.supp ((i : ℕ) + 1), by
    simp_rw [natDegree_sum_typeLayer, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hS : Function.support (fun f => (Φ.1 f).1 * f.1.natDegree) ⊆ ↑Φ.supp := by
      intro f hf
      by_contra h
      exact hf (by simp [Φ.fst_eq_zero_of_notMem_supp f h])
    refine Eq.trans ?_ Φ.2.2
    rw [finsum_eq_sum_of_support_subset _ hS]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    rw [sum_count_mul_eq_sum _ (fun x hx => Φ.pos_and_le_of_mem_parts f hx),
      (Φ.1 f).2.parts_sum]⟩
  invFun c := ⟨typeOfLayers c.1, by
    set U := Finset.univ.biUnion fun i => (c.1 i).toFinset
    have hzero : ∀ f ∉ U, ∀ i, (c.1 i).count f = 0 := fun f hf i =>
      Multiset.count_eq_zero.mpr fun hfi =>
        hf (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Multiset.mem_toFinset.mpr hfi⟩)
    have hsupp : Function.support (fun f => (typeOfLayers c.1 f).1) ⊆ ↑U := by
      intro f hf
      by_contra h
      exact hf (by simp [typeOfLayers_fst, hzero f h])
    refine ⟨U.finite_toSet.subset hsupp, ?_⟩
    rw [finsum_eq_sum_of_support_subset _
      ((Function.support_mul_subset_left _ _).trans hsupp)]
    simp_rw [typeOfLayers_fst, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [← c.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_multiset_map_count, Finset.mul_sum,
      Finset.sum_subset (s₁ := (c.1 i).toFinset) (s₂ := U)
      (fun f hf => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hf⟩)
      (fun f _ hf => by
        rw [Multiset.count_eq_zero.mpr (by simpa using hf), zero_smul, mul_zero])]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [smul_eq_mul, mul_assoc]⟩
  left_inv Φ := by
    apply Subtype.ext
    funext f
    apply sigma_partition_ext
    simp only
    rw [typeOfLayers_parts]
    simp_rw [count_typeLayer Φ.1 _ Φ.fst_eq_zero_of_notMem_supp]
    exact sum_replicate_count _ (fun x hx => Φ.pos_and_le_of_mem_parts f hx)
  right_inv c := by
    refine Subtype.ext (funext fun i => ?_)
    ext f
    simp only
    rw [count_typeLayer _ _ (fun f hf => by simpa [OrbitTypes.supp] using hf), typeOfLayers_parts,
      count_sum_replicate]

open Classical in
/-- The number of families `(c_1, …, c_n)` of multisets of monic irreducible polynomials with
`∑_i i deg c_i = n` is `∑_{λ ⊢ n} q^{ℓ(λ)}`. -/
theorem card_orbitLayers [Fintype F] (n : ℕ) :
    Nat.card (OrbitLayers F n) = ∑ p : n.Partition, Fintype.card F ^ Multiset.card p.parts := by
  let π : OrbitLayers F n → n.Partition := fun c =>
    partitionOfMultiplicities (fun i => ((c.1 i).map fun f => f.1.natDegree).sum) c.2
  have hfib : ∀ p, {c // π c = p} ≃ Π i : Fin n,
      {s : Multiset {f : F[X] // f.Monic ∧ Irreducible f} //
        (s.map fun f => f.1.natDegree).sum = p.parts.count ((i : ℕ) + 1)} := fun p =>
    { toFun := fun c i => ⟨c.1.1 i, by
        obtain ⟨c, rfl⟩ := c
        exact (count_sum_replicate (fun i => ((c.1 i).map fun f => f.1.natDegree).sum) i).symm⟩
      invFun := fun s => ⟨⟨fun i => (s i).1, by
          simp_rw [(s _).2]
          rw [sum_count_mul_eq_sum _ (fun x hx => pos_and_le_of_mem_parts p hx), p.parts_sum]⟩, by
        apply Nat.Partition.ext
        simp only [π, partitionOfMultiplicities]
        simp_rw [(s _).2]
        exact sum_replicate_count _ (fun x hx => pos_and_le_of_mem_parts p hx)⟩
      left_inv := fun c => rfl
      right_inv := fun s => rfl }
  have : ∀ p, Finite {c // π c = p} := fun p => Finite.of_equiv _ (hfib p).symm
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π), Nat.card_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.card_congr (hfib p), Nat.card_pi]
  simp_rw [card_multiset_monicIrreducible]
  rw [Finset.prod_pow_eq_pow_sum, sum_count_eq_card _ (fun x hx => pos_and_le_of_mem_parts p hx)]

variable (F) in
/-- The number of finitely supported `Φ : I → Par` with `∑_f |Φ(f)| deg f = n` is
`∑_{λ ⊢ n} q^{ℓ(λ)}`. -/
theorem card_orbitTypes_eq_sum_partitions [Fintype F] (n : ℕ) :
    Nat.card {Φ : {f : F[X] // f.Monic ∧ Irreducible f} → Σ m : ℕ, m.Partition //
      (Function.support fun f => (Φ f).1).Finite ∧ ∑ᶠ f, (Φ f).1 * (f : F[X]).natDegree = n} =
      ∑ p : n.Partition, Fintype.card F ^ Multiset.card p.parts :=
  (Nat.card_congr (orbitTypesEquivLayers n)).trans (card_orbitLayers n)

end OrbitTypes

section GeneratingFunction

open PowerSeries PowerSeries.WithPiTopology

/-- `∏_{j ≥ 1} (1 - a x^j)^{-1} = ∑_n (∑_{λ ⊢ n} a^{ℓ(λ)}) x^n`. -/
theorem hasProd_inv_one_sub_C_mul_X_pow {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K] (a : K) :
    HasProd (fun j : ℕ => (1 - PowerSeries.C a * PowerSeries.X ^ (j + 1))⁻¹)
      (mk fun n => ∑ p : n.Partition, a ^ Multiset.card p.parts) := by
  classical
  have h := Nat.Partition.hasProd_genFun (R := K) (fun _ j => a ^ j)
  have hgen : Nat.Partition.genFun (fun _ j => a ^ j) =
      (mk fun n => ∑ p : n.Partition, a ^ Multiset.card p.parts : K⟦X⟧) := by
    ext n
    rw [Nat.Partition.coeff_genFun, coeff_mk]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finsupp.prod, Multiset.toFinsupp_support]
    simp_rw [Multiset.toFinsupp_apply]
    rw [Finset.prod_pow_eq_pow_sum, Multiset.toFinset_sum_count_eq]
  have hfun : (fun i : ℕ =>
      1 + ∑' j : ℕ, a ^ (j + 1) • (PowerSeries.X : K⟦X⟧) ^ ((i + 1) * (j + 1))) =
      fun j : ℕ => (1 - PowerSeries.C a * PowerSeries.X ^ (j + 1))⁻¹ := by
    funext i
    set f : K⟦X⟧ := PowerSeries.C a * PowerSeries.X ^ (i + 1) with hf
    have hf0 : constantCoeff f = 0 := by simp [hf]
    have hterm : ∀ j,
        a ^ (j + 1) • (PowerSeries.X : K⟦X⟧) ^ ((i + 1) * (j + 1)) = f ^ (j + 1) := by
      intro j
      rw [hf, mul_pow, ← map_pow, pow_mul, PowerSeries.smul_eq_C_mul]
    simp_rw [hterm]
    have h1 : 1 + ∑' j, f ^ (j + 1) = ∑' j, f ^ j := by
      rw [(summable_pow_of_constantCoeff_eq_zero hf0).tsum_eq_zero_add, pow_zero]
    rw [h1, PowerSeries.eq_inv_iff_mul_eq_one (by simp [hf0]),
      tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hf0]
  rwa [hgen, hfun] at h

end GeneratingFunction

end EnumerativeCombinatorics
