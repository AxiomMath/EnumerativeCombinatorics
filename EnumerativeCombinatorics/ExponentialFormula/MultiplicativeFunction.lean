/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Basic
public import EnumerativeCombinatorics.PowerSeries.EGFOperations
public import EnumerativeCombinatorics.ExponentialFormula.PartitionSumRelabel
public import EnumerativeCombinatorics.IncidenceAlgebra.Basic
public import EnumerativeCombinatorics.ExponentialFormula.PartitionLatticeInterval
public import EnumerativeCombinatorics.ExponentialFormula.CompositionalFormula
public import EnumerativeCombinatorics.ExponentialFormula.PermutationFormula

/-!
# Multiplicative functions on the partition lattices (Section 5.1)

## Multiplicative functions on the partition lattices (Section 5.1)

Section 5.1 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 7-8: the
decomposition (5.11) of an interval `[σ, π]` of the partition lattice as a product of partition
lattices (Vol. 1, Example 3.10.4), Lemma 5.1.10 (convolutions of multiplicative functions are
multiplicative), the identity `δ`, Theorem 5.1.11 (`φ(F) = E_F` is a bijection from the
multiplicative functions onto `xK[[x]]` with `φ(FG) = E_G(E_F(x))`) and Proposition 5.1.12.

This file proves that the zeta function is multiplicative
(`isPartitionMultiplicativeWith_zeta`), Lemma 5.1.10 (`isPartitionMultiplicativeWith_mul`), the
identity `δ` (`isPartitionMultiplicativeWith_one`), Theorem 5.1.11 (`multiplicativeEGF_eq_egf`,
`bijOn_multiplicativeEGF`, `multiplicativeEGF_mul`) and Proposition 5.1.12
(`isPartitionMultiplicative_inv`); the decomposition (5.11) (`bijOn_inducedBlockPartition_parts`,
`exists_orderIso_Icc_inducedBlockPartition`) is in
`EnumerativeCombinatorics.ExponentialFormula.PartitionLatticeInterval`.

## Convolutions of multiplicative functions (Lemma 5.1.10)

Stanley, *Enumerative Combinatorics* Vol. 2, pp. 7-8: the convolution of two multiplicative
functions on `Π = (Π_1, Π_2, …)` is multiplicative, and the identity `δ` is multiplicative.

For `F` multiplicative with `f` and `G` multiplicative with `g`, and `σ ≤ τ ≤ π` in `Π_n`, the
product `F_n(σ, τ) G_n(τ, π)` is the product over the blocks `B` of `π` of the weight
`(∏_{E ∈ ρ} f(#E)) g(#ρ)` of the partition `ρ` of `σ_B = {C ∈ σ : C ⊆ B}` induced by `τ`.
Summing over the interval `[σ, π] ≅ ∏_{B ∈ π} Π(σ_B)` and expanding the product of sums gives
`(FG)_n(σ, π) = ∏_{B ∈ π} ∑_{ρ ∈ Π(σ_B)} w(ρ)`, and each factor is `(FG)_{#σ_B}(0̂, 1̂)`, after
relabelling `σ_B` by `[#σ_B]`.

### Main results

* `EnumerativeCombinatorics.isPartitionMultiplicativeWith_mul`: `FG` is multiplicative
  with the function `n ↦ (FG)_n(0̂, 1̂)`.
* `EnumerativeCombinatorics.isPartitionMultiplicativeWith_one`: `δ` is multiplicative
  with the function `n ↦ δ_{1n}`.

### Implementation notes

The book's proof goes through products of incidence functions; the proof here sums over the
interval `[σ, π]` directly, transported along the decomposition (5.11).

### References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]

## The map `φ` on multiplicative functions (Theorem 5.1.11, Proposition 5.1.12)

Stanley, *Enumerative Combinatorics* Vol. 2, p. 8: `φ(F) = ∑_{n ≥ 1} F_n(0̂, 1̂) xⁿ/n!` is a
bijection from the multiplicative functions onto `xK[[x]]` with `φ(FG) = φ(G)(φ(F)(x))`, and the
inverse of an invertible multiplicative function is multiplicative.

### Main definitions

* `multiplicativeOfFun f`: the multiplicative function with function `f`.
* `multiplicativeInvFun F`: the function of the inverse of a multiplicative function `F`.

### Main results

* `bijOn_multiplicativeEGF`: `φ` is a bijection from the multiplicative functions onto the power
  series with zero constant term (Theorem 5.1.11).
* `multiplicativeEGF_mul`: `φ(FG) = φ(G)(φ(F)(x))` (Theorem 5.1.11).
* `isPartitionMultiplicative_inv`: the inverse of an invertible multiplicative function is
  multiplicative (Proposition 5.1.12).

### Implementation notes

Proposition 5.1.12 is proved without compositional inverses of power series: the function `g` of
the multiplicative function `G` with `FG = δ` is defined by the recursion
`(FG)_n(0̂, 1̂) = ∑_π F_n(0̂, π) g(#π) = δ_{n1}`, solved for `g(n)` (the term `π = 0̂` is
`F_n(0̂, 0̂) g(n)`, with `F_n(0̂, 0̂)` a unit); then `FG = δ` by injectivity of `φ`, so `G = F⁻¹`.

### References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999, pp. 7-8.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

section Relabel

variable {T T' : Type*} [Fintype T] [Fintype T'] [DecidableEq T] [DecidableEq T']

/-- Relabelling a partition of a finite type along a bijection `T ≃ T'`. -/
noncomputable def Finpartition.relabelUniv (e : T ≃ T') (P : Finpartition (univ : Finset T)) :
    Finpartition (univ : Finset T') :=
  (P.map (finsetCongrOrderIso e)).copy (by simp [finsetCongrOrderIso, Equiv.finsetCongr_apply])

/-- The blocks of `Finpartition.relabelUniv e P` are the images under `e` of the blocks of `P`. -/
theorem Finpartition.parts_relabelUniv (e : T ≃ T') (P : Finpartition (univ : Finset T)) :
    (Finpartition.relabelUniv e P).parts =
      P.parts.map (finsetCongrOrderIso e).toEquiv.toEmbedding := rfl

/-- Relabelling along `e` and then along `e.symm` recovers the original partition. -/
theorem Finpartition.relabelUniv_symm_relabelUniv (e : T ≃ T')
    (P : Finpartition (univ : Finset T)) :
    Finpartition.relabelUniv e.symm (Finpartition.relabelUniv e P) = P := by
  ext1
  rw [Finpartition.parts_relabelUniv, Finpartition.parts_relabelUniv, Finset.map_map]
  ext X
  simp [finsetCongrOrderIso, Equiv.finsetCongr_apply, Finset.map_map]

/-- Relabelling partitions along a bijection `T ≃ T'` is a bijection `Π(T) ≃ Π(T')`. -/
noncomputable def Finpartition.relabelUnivEquiv (e : T ≃ T') :
    Finpartition (univ : Finset T) ≃ Finpartition (univ : Finset T') where
  toFun := Finpartition.relabelUniv e
  invFun := Finpartition.relabelUniv e.symm
  left_inv := Finpartition.relabelUniv_symm_relabelUniv e
  right_inv P := by simpa using Finpartition.relabelUniv_symm_relabelUniv e.symm P

/-- Relabelling preserves the number of blocks. -/
theorem Finpartition.card_parts_relabelUniv (e : T ≃ T') (P : Finpartition (univ : Finset T)) :
    #(Finpartition.relabelUniv e P).parts = #P.parts := by
  rw [Finpartition.parts_relabelUniv, card_map]

/-- Relabelling preserves block sizes: the product of `φ (#E)` over the blocks `E` is unchanged. -/
theorem Finpartition.prod_parts_relabelUniv {M : Type*} [CommMonoid M] (e : T ≃ T')
    (P : Finpartition (univ : Finset T)) (φ : ℕ → M) :
    ∏ E ∈ (Finpartition.relabelUniv e P).parts, φ #E = ∏ E ∈ P.parts, φ #E := by
  rw [Finpartition.parts_relabelUniv, prod_map]
  simp [finsetCongrOrderIso, Equiv.finsetCongr_apply]

end Relabel

section Blocks

variable {α : Type*} [DecidableEq α] {S : Finset α}

/-- Two blocks of a partition that both contain a common nonempty set are equal. -/
theorem eq_of_subset_of_mem_parts {P : Finpartition S} {B B' D : Finset α} (hB : B ∈ P.parts)
    (hB' : B' ∈ P.parts) (hD : D.Nonempty) (h : D ⊆ B) (h' : D ⊆ B') : B = B' := by
  obtain ⟨x, hx⟩ := hD
  exact P.eq_of_mem_parts hB hB' (h hx) (h' hx)

/-- If `τ ≤ π`, every block of `τ` lies in exactly one block of `π`, so a product over the blocks
of `τ` splits along the blocks of `π`. -/
theorem prod_parts_eq_prod_prod_filter {τ π : Finpartition S} (h : τ ≤ π) {M : Type*}
    [CommMonoid M] (φ : Finset α → M) :
    ∏ D ∈ τ.parts, φ D = ∏ B ∈ π.parts, ∏ D ∈ τ.parts with D ⊆ B, φ D := by
  rw [prod_comm' (t' := τ.parts) (s' := fun D => π.parts.filter (D ⊆ ·))]
  · refine prod_congr rfl fun D hD => ?_
    obtain ⟨B, hB, hDB⟩ := h hD
    rw [show π.parts.filter (D ⊆ ·) = {B} from ?_, prod_singleton]
    ext B'
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hB', hDB'⟩ => eq_of_subset_of_mem_parts hB' hB (τ.nonempty_of_mem_parts hD) hDB'
      hDB, fun h => h ▸ ⟨hB, hDB⟩⟩
  · intro B D
    simp only [mem_filter]
    tauto

/-- If `σ ≤ π` and `x ∈ B ∈ π`, the block of `σ` containing `x` lies in `B`. -/
theorem part_mem_filter_subset {σ π : Finpartition S} (h : σ ≤ π) {B : Finset α}
    (hB : B ∈ π.parts) {x : α} (hx : x ∈ B) : σ.part x ∈ {C ∈ σ.parts | C ⊆ B} := by
  have hxS : x ∈ S := π.le hB hx
  obtain ⟨B', hB', hsub⟩ := h (σ.part_mem.2 hxS)
  have hBB : B' = B := π.eq_of_mem_parts hB' hB (hsub (σ.mem_part hxS)) hx
  exact mem_filter.2 ⟨σ.part_mem.2 hxS, hBB ▸ hsub⟩

/-- If `σ ≤ π`, every block `B` of `π` contains some block of `σ`. -/
theorem nonempty_filter_subset {σ π : Finpartition S} (h : σ ≤ π) {B : Finset α}
    (hB : B ∈ π.parts) : ({C ∈ σ.parts | C ⊆ B} : Finset (Finset α)).Nonempty := by
  obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts hB
  exact ⟨_, part_mem_filter_subset h hB hx⟩

/-- For a block `B` of `π` and `D ⊆ B`, the number of elements of `σ_B = {C ∈ σ : C ⊆ B}` contained
in `D` equals the number of blocks of `σ` contained in `D`. -/
theorem card_filter_subset_val (σ π : Finpartition S) (B : π.parts) {D : Finset α}
    (hD : D ⊆ (B : Finset α)) :
    #({C | C.1 ⊆ D} : Finset {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}}) =
      #{C ∈ σ.parts | C ⊆ D} := by
  refine card_nbij (fun C => C.1) ?_ (fun _ _ _ _ => Subtype.ext) ?_
  · intro C hC
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hC ⊢
    exact ⟨(mem_filter.1 C.2).1, hC⟩
  · intro C hC
    simp only [coe_filter, Set.mem_ofPred_eq] at hC
    exact ⟨⟨C, mem_filter.2 ⟨hC.1, hC.2.trans hD⟩⟩, by simpa using hC.2, rfl⟩

end Blocks

variable {K : Type*} [CommRing K]

/-- The weight `(∏_{E ∈ ρ} f(#E)) g(#ρ)` of a partition `ρ`: the summand of the sum (5.3). -/
def blockWeight (f g : ℕ → K) {T : Type*} [DecidableEq T] {s : Finset T}
    (ρ : Finpartition s) : K :=
  (∏ E ∈ ρ.parts, f #E) * g #ρ.parts

/-- The weight of a partition is invariant under relabelling. -/
theorem blockWeight_relabelUniv {T T' : Type*} [Fintype T] [Fintype T'] [DecidableEq T]
    [DecidableEq T'] (f g : ℕ → K) (e : T ≃ T') (P : Finpartition (univ : Finset T)) :
    blockWeight f g (Finpartition.relabelUniv e P) = blockWeight f g P := by
  rw [blockWeight, blockWeight, Finpartition.prod_parts_relabelUniv,
    Finpartition.card_parts_relabelUniv]

variable {F G : PartitionIncidence K} {f g : ℕ → K}

/-- For `m ≥ 1`, `(FG)_m(0̂, 1̂) = ∑_{ρ ∈ Π_m} (∏_{E ∈ ρ} f(#E)) g(#ρ)`. -/
theorem mul_apply_bot_top_eq_sum (hF : IsPartitionMultiplicativeWith F f)
    (hG : IsPartitionMultiplicativeWith G g) {m : ℕ} (hm : 0 < m) :
    (F * G) m ⊥ ⊤ = ∑ ρ : SetPartitionLattice m, blockWeight f g ρ := by
  have hne : (univ : Finset (Fin m)) ≠ ⊥ :=
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩).ne_empty
  have htop : (⊤ : SetPartitionLattice m).parts = {univ} :=
    (subset_singleton_iff.1 (Finpartition.parts_top_subset _)).resolve_left
      ((⊤ : SetPartitionLattice m).parts_nonempty hne).ne_empty
  rw [Pi.mul_apply, IncidenceAlgebra.mul_apply, Icc_bot_top]
  refine sum_congr rfl fun ρ _ => ?_
  rw [hF m ⊥ ρ bot_le, hG m ρ ⊤ le_top, htop, prod_singleton, blockWeight,
    filter_true_of_mem (fun C _ => subset_univ C)]
  congr 1
  refine prod_congr rfl fun E _ => ?_
  rw [Finpartition.parts_bot, filter_map, card_map]
  congr 2
  ext x
  simp

/-- For `m ≥ 1` and a finite type `T` with `m` elements,
`(FG)_m(0̂, 1̂) = ∑_{ρ ∈ Π(T)} (∏_{E ∈ ρ} f(#E)) g(#ρ)`. -/
theorem mul_apply_bot_top_eq_sum_of_equiv (hF : IsPartitionMultiplicativeWith F f)
    (hG : IsPartitionMultiplicativeWith G g) {m : ℕ} (hm : 0 < m) {T : Type*} [Fintype T]
    [DecidableEq T] (e : T ≃ Fin m) :
    (F * G) m ⊥ ⊤ = ∑ ρ : Finpartition (univ : Finset T), blockWeight f g ρ := by
  rw [mul_apply_bot_top_eq_sum hF hG hm]
  exact (Fintype.sum_equiv (Finpartition.relabelUnivEquiv e) _ _ fun ρ =>
    (blockWeight_relabelUniv f g e ρ).symm).symm

/-- For `σ ≤ τ ≤ π`, `F_n(σ, τ) G_n(τ, π)` is the product over the blocks `B` of `π` of the
weight of the partition of `σ_B` induced by `τ`. -/
theorem apply_mul_apply_eq_prod_blockWeight (hF : IsPartitionMultiplicativeWith F f)
    (hG : IsPartitionMultiplicativeWith G g) {n : ℕ} {σ τ π : SetPartitionLattice n}
    (hστ : σ ≤ τ) (hτπ : τ ≤ π) :
    F n σ τ * G n τ π = ∏ B : π.parts, blockWeight f g (inducedBlockPartition σ π τ B) := by
  rw [hF n σ τ hστ, hG n τ π hτπ, prod_parts_eq_prod_prod_filter hτπ, ← prod_mul_distrib,
    ← prod_coe_sort π.parts]
  refine prod_congr rfl fun B _ => ?_
  have hbij := bijOn_inducedBlockPartition_parts σ π τ hστ hτπ B
  rw [← coe_filter] at hbij
  rw [blockWeight]
  congr 1
  · refine prod_nbij _ (fun D hD => hbij.mapsTo hD) hbij.injOn hbij.surjOn fun D hD => ?_
    rw [card_filter_subset_val σ π B (mem_filter.1 hD).2]
  · rw [card_nbij _ hbij.mapsTo hbij.injOn hbij.surjOn]

/-- Lemma 5.1.10: the convolution of two multiplicative functions is multiplicative, with function
`n ↦ (F * G)_n(0̂, 1̂)`. -/
@[enumerative_combinatorics "lem_5_1_10"]
theorem isPartitionMultiplicativeWith_mul
    (F G : PartitionIncidence K) (hF : IsPartitionMultiplicative F)
    (hG : IsPartitionMultiplicative G) :
    IsPartitionMultiplicativeWith (F * G) (fun n => (F * G) n ⊥ ⊤) := by
  obtain ⟨f, hF⟩ := hF
  obtain ⟨g, hG⟩ := hG
  intro n σ π hσπ
  obtain ⟨e, he⟩ := exists_orderIso_Icc_inducedBlockPartition σ π hσπ
  rw [Pi.mul_apply, IncidenceAlgebra.mul_apply,
    sum_subtype (p := (· ∈ Set.Icc σ π)) _ (fun τ => by rw [Finset.mem_Icc, Set.mem_Icc])]
  calc ∑ τ : Set.Icc σ π, F n σ τ * G n τ π
      = ∑ τ : Set.Icc σ π, ∏ B : π.parts, blockWeight f g (e τ B) := by
        refine Fintype.sum_congr _ _ fun τ => ?_
        rw [he]
        exact apply_mul_apply_eq_prod_blockWeight hF hG τ.2.1 τ.2.2
    _ = ∑ ρ : (∀ B : π.parts, Finpartition
          (univ : Finset {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset (Fin n))}})),
          ∏ B, blockWeight f g (ρ B) :=
        Fintype.sum_equiv e.toEquiv _ _ fun τ => rfl
    _ = ∏ B : π.parts, ∑ ρ : Finpartition
          (univ : Finset {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset (Fin n))}}),
          blockWeight f g ρ :=
        (Fintype.prod_sum _).symm
    _ = ∏ B : π.parts, (F * G) #{C ∈ σ.parts | C ⊆ (B : Finset (Fin n))} ⊥ ⊤ := by
        refine Fintype.prod_congr _ _ fun B => ?_
        rw [mul_apply_bot_top_eq_sum_of_equiv hF hG
          (card_pos.2 (nonempty_filter_subset hσπ B.2))
          (Fintype.equivFinOfCardEq (Fintype.card_coe _))]
    _ = _ := prod_coe_sort π.parts (fun B => (F * G) #{C ∈ σ.parts | C ⊆ B} ⊥ ⊤)

/-- The identity `δ` of `∀ n, I(Π_n, K)` is multiplicative with `δ(n) = δ_{1n}` (p. 8). -/
@[enumerative_combinatorics "lem_5_1_p8_delta"]
theorem isPartitionMultiplicativeWith_one :
    IsPartitionMultiplicativeWith (1 : PartitionIncidence K) (fun n => if n = 1 then 1 else 0) := by
  intro n σ π hσπ
  rw [Pi.one_apply, IncidenceAlgebra.one_apply]
  split_ifs with h
  · subst h
    refine (prod_eq_one fun B hB => if_pos (card_eq_one.2 ⟨B, ?_⟩)).symm
    ext C
    simp only [mem_filter, mem_singleton]
    refine ⟨fun ⟨hC, hCB⟩ => eq_of_subset_of_mem_parts hC hB (σ.nonempty_of_mem_parts hC)
      subset_rfl hCB, ?_⟩
    rintro rfl
    exact ⟨hB, subset_rfl⟩
  · symm
    by_cases hex : ∃ B ∈ π.parts, #{C ∈ σ.parts | C ⊆ B} ≠ 1
    · obtain ⟨B, hB, hne⟩ := hex
      exact prod_eq_zero hB (if_neg hne)
    simp only [not_exists, not_and, not_not] at hex
    refine absurd (le_antisymm hσπ fun B hB => ?_) h
    obtain ⟨C, hC⟩ := card_eq_one.1 (hex B hB)
    refine ⟨C, (mem_filter.1 (hC ▸ mem_singleton_self C)).1, fun x hx => ?_⟩
    have hpart := part_mem_filter_subset hσπ hB hx
    rw [hC, mem_singleton] at hpart
    exact hpart ▸ σ.mem_part (π.le hB hx)

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset PowerSeries

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- For `F` multiplicative with function `f`, `φ(F) = ∑_{n ≥ 1} f(n) xⁿ/n!`. -/
@[enumerative_combinatorics "lem_5_1_p8_phi_egf"]
theorem multiplicativeEGF_eq_egf {F : PartitionIncidence K}
    {f : ℕ → K} (hF : IsPartitionMultiplicativeWith F f) :
    multiplicativeEGF F = egf fun n => if n = 0 then 0 else f n := by
  unfold multiplicativeEGF
  congr 1
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hne : (univ : Finset (Fin n)) ≠ ⊥ :=
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).ne_empty
    have htop : (⊤ : SetPartitionLattice n).parts = {univ} := by
      apply Finset.Subset.antisymm (Finpartition.parts_top_subset _)
      rw [Finset.singleton_subset_iff]
      obtain ⟨B, hB⟩ := (⊤ : SetPartitionLattice n).parts_nonempty hne
      have := Finpartition.parts_top_subset (univ : Finset (Fin n)) hB
      rw [Finset.mem_singleton] at this
      exact this ▸ hB
    rw [if_neg hn.ne', if_neg hn.ne', hF n ⊥ ⊤ bot_le, htop, prod_singleton]
    congr 1
    rw [filter_true_of_mem (fun C _ => subset_univ C), Finpartition.card_bot, card_univ,
      Fintype.card_fin]

/-! ### Blocks of partitions -/

section Finpartition

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- If `σ ≤ π`, every block of `π` contains at least one block of `σ`. -/
theorem card_filter_subset_pos {σ π : Finpartition s} (h : σ ≤ π) {B : Finset α}
    (hB : B ∈ π.parts) : 0 < #{C ∈ σ.parts | C ⊆ B} := by
  obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts hB
  obtain ⟨C, hC, hxC⟩ := σ.exists_mem (π.le hB hx)
  obtain ⟨B', hB', hCB'⟩ := h hC
  have hBB : B' = B := π.eq_of_mem_parts hB' hB (hCB' hxC) hx
  exact card_pos.2 ⟨C, mem_filter.2 ⟨hC, hBB ▸ hCB'⟩⟩

/-- The blocks of the discrete partition inside `B ⊆ s` are the singletons of `B`. -/
theorem card_filter_bot_subset {B : Finset α} (hB : B ⊆ s) :
    #{C ∈ (⊥ : Finpartition s).parts | C ⊆ B} = #B := by
  rw [Finpartition.parts_bot, filter_map, card_map]
  congr 1
  ext a
  simp only [mem_filter, Function.comp_apply, Function.Embedding.coeFn_mk, singleton_subset_iff]
  exact ⟨And.right, fun h => ⟨hB h, h⟩⟩

/-- The indiscrete partition of a nonempty set has the single block `s`. -/
theorem parts_top_eq_singleton (hs : s.Nonempty) : (⊤ : Finpartition s).parts = {s} := by
  apply Finset.Subset.antisymm (Finpartition.parts_top_subset _)
  rw [Finset.singleton_subset_iff]
  obtain ⟨B, hB⟩ := (⊤ : Finpartition s).parts_nonempty hs.ne_empty
  have := Finpartition.parts_top_subset s hB
  rw [Finset.mem_singleton] at this
  exact this ▸ hB

/-- A partition other than the discrete one has fewer blocks than `s` has elements. -/
theorem card_parts_lt_of_ne_bot {P : Finpartition s} (hP : P ≠ ⊥) : #P.parts < #s := by
  refine lt_of_le_of_ne P.card_parts_le_card fun h => hP ?_
  have h1 : ∀ B ∈ P.parts, 1 = #B := by
    have hsum := P.sum_card_parts
    rw [← h, card_eq_sum_ones] at hsum
    exact (sum_eq_sum_iff_of_le fun B hB => (P.nonempty_of_mem_parts hB).card_pos).1 hsum.symm
  refine le_antisymm (fun B hB => ?_) bot_le
  obtain ⟨a, rfl⟩ := card_eq_one.1 (h1 B hB).symm
  exact ⟨{a}, Finpartition.mem_bot_iff.2 ⟨a, P.le hB (mem_singleton_self a), rfl⟩, le_rfl⟩

end Finpartition

/-! ### Values of a multiplicative function -/

section Values

variable {F G : PartitionIncidence K} {f g : ℕ → K}

omit [Algebra ℚ K] in
/-- If `F` is multiplicative with function `f`, then `F_n(0̂, π) = ∏_{B ∈ π} f(#B)`. -/
theorem IsPartitionMultiplicativeWith.apply_bot (hF : IsPartitionMultiplicativeWith F f) (n : ℕ)
    (π : SetPartitionLattice n) : F n ⊥ π = ∏ B ∈ π.parts, f #B := by
  rw [hF n ⊥ π bot_le]
  exact prod_congr rfl fun B hB => by rw [card_filter_bot_subset (π.le hB)]

omit [Algebra ℚ K] in
/-- If `F` is multiplicative with function `f` and `n > 0`, then `F_n(π, 1̂) = f(#π)`. -/
theorem IsPartitionMultiplicativeWith.apply_top (hF : IsPartitionMultiplicativeWith F f) {n : ℕ}
    (hn : 0 < n) (π : SetPartitionLattice n) : F n π ⊤ = f #π.parts := by
  rw [hF n π ⊤ le_top, parts_top_eq_singleton (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩), prod_singleton,
    filter_true_of_mem fun C _ => subset_univ C]

omit [Algebra ℚ K] in
/-- If `F` is multiplicative with function `f` and `n > 0`, then `F_n(0̂, 1̂) = f(n)`. -/
theorem IsPartitionMultiplicativeWith.apply_bot_top (hF : IsPartitionMultiplicativeWith F f)
    {n : ℕ} (hn : 0 < n) : F n ⊥ ⊤ = f n := by
  rw [IsPartitionMultiplicativeWith.apply_top hF hn, Finpartition.card_bot, card_univ,
    Fintype.card_fin]

omit [Algebra ℚ K] in
/-- A multiplicative function is determined by the values `f(n)`, `n ≥ 1`, of its function. -/
theorem IsPartitionMultiplicativeWith.eq (hF : IsPartitionMultiplicativeWith F f)
    (hG : IsPartitionMultiplicativeWith G g) (h : ∀ n, 0 < n → f n = g n) : F = G := by
  funext n
  ext σ π
  by_cases hσπ : σ ≤ π
  · rw [hF n σ π hσπ, hG n σ π hσπ]
    exact prod_congr rfl fun B hB => h _ (card_filter_subset_pos hσπ hB)
  · rw [IncidenceAlgebra.apply_eq_zero_of_not_le hσπ, IncidenceAlgebra.apply_eq_zero_of_not_le hσπ]

end Values

/-- The multiplicative function with function `f`: `F_n(σ, π) = ∏_{B ∈ π} f(#{C ∈ σ | C ⊆ B})`
for `σ ≤ π`, and `0` otherwise. -/
noncomputable def multiplicativeOfFun (f : ℕ → K) : PartitionIncidence K := fun _ =>
  { toFun σ π := haveI := Classical.propDecidable (σ ≤ π)
      if σ ≤ π then ∏ B ∈ π.parts, f #{C ∈ σ.parts | C ⊆ B} else 0
    eq_zero_of_not_le' _ _ h := if_neg h }

omit [Algebra ℚ K] in
/-- `multiplicativeOfFun f` is multiplicative with function `f`. -/
theorem isPartitionMultiplicativeWith_multiplicativeOfFun (f : ℕ → K) :
    IsPartitionMultiplicativeWith (multiplicativeOfFun f) f :=
  fun _ _ _ h => if_pos h

/-- The `n`-th coefficient of `φ(F)` is `F_n(0̂, 1̂) / n!` for `n > 0`, and `0` for `n = 0`. -/
theorem coeff_multiplicativeEGF (F : PartitionIncidence K) (n : ℕ) :
    coeff n (multiplicativeEGF F) =
      algebraMap ℚ K (1 / n.factorial) * if n = 0 then 0 else F n ⊥ ⊤ :=
  by rw [multiplicativeEGF, egf, coeff_mk]

/-- In a `ℚ`-algebra, `(1 / n!) · n! = 1`. -/
theorem algebraMap_inv_factorial_mul (n : ℕ) :
    algebraMap ℚ K (1 / n.factorial) * algebraMap ℚ K n.factorial = 1 := by
  rw [← map_mul, one_div_mul_cancel (Nat.cast_ne_zero.2 n.factorial_ne_zero), map_one]

/-- Theorem 5.1.11, first part: `φ` is a bijection from `M(Π)` onto `xK[[x]]`. -/
@[enumerative_combinatorics "thm_5_1_11a"]
theorem bijOn_multiplicativeEGF :
    Set.BijOn (multiplicativeEGF (K := K)) (multiplicativeFunctions K)
      {P | constantCoeff P = 0} := by
  refine ⟨fun F _ => ?_, ?_, ?_⟩
  · change constantCoeff (multiplicativeEGF F) = 0
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_multiplicativeEGF, if_pos rfl, mul_zero]
  · rintro F ⟨f, hf⟩ G ⟨g, hg⟩ hFG
    refine IsPartitionMultiplicativeWith.eq hf hg fun n hn => ?_
    have := congrArg (coeff n) hFG
    rw [coeff_multiplicativeEGF, coeff_multiplicativeEGF, if_neg hn.ne', if_neg hn.ne',
      IsPartitionMultiplicativeWith.apply_bot_top hf hn,
      IsPartitionMultiplicativeWith.apply_bot_top hg hn] at this
    have hu : IsUnit (algebraMap ℚ K (1 / n.factorial)) :=
      ⟨⟨_, _, algebraMap_inv_factorial_mul n, by rw [mul_comm, algebraMap_inv_factorial_mul]⟩,
        rfl⟩
    exact hu.mul_left_cancel this
  · intro P hP
    refine ⟨multiplicativeOfFun fun n => algebraMap ℚ K n.factorial * coeff n P,
      ⟨_, isPartitionMultiplicativeWith_multiplicativeOfFun _⟩, ?_⟩
    rw [multiplicativeEGF_eq_egf (isPartitionMultiplicativeWith_multiplicativeOfFun _)]
    ext n
    simp only [egf, coeff_mk]
    split_ifs with hn
    · subst hn
      rw [mul_zero, coeff_zero_eq_constantCoeff_apply]
      exact hP.symm
    · rw [← mul_assoc, algebraMap_inv_factorial_mul, one_mul]

/-- Theorem 5.1.11, second part: `φ(FG) = E_G(E_F(x))` for multiplicative `F`, `G`. -/
@[enumerative_combinatorics "thm_5_1_11b"]
theorem multiplicativeEGF_mul {F G : PartitionIncidence K}
    (hF : IsPartitionMultiplicative F) (hG : IsPartitionMultiplicative G) :
    multiplicativeEGF (F * G) = (multiplicativeEGF G).subst (multiplicativeEGF F) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨g, hg⟩ := hG
  rw [multiplicativeEGF_eq_egf hf, multiplicativeEGF_eq_egf hg,
    ← egf_partitionSum_eq_subst (fun n => if n = 0 then 0 else f n) _ (if_pos rfl)]
  unfold multiplicativeEGF
  congr 1
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [if_pos rfl]
    refine (sum_eq_zero fun π _ => ?_).symm
    rw [Finpartition.parts_eq_empty_iff.2 (by simp)]
    simp
  · rw [if_neg hn.ne', Pi.mul_apply, IncidenceAlgebra.mul_apply, Icc_bot_top]
    refine sum_congr rfl fun π _ => ?_
    rw [IsPartitionMultiplicativeWith.apply_bot hf, IsPartitionMultiplicativeWith.apply_top hg hn]
    beta_reduce
    rw [if_neg (π.parts_nonempty (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩).ne_empty).card_pos.ne']
    congr 1
    exact prod_congr rfl fun B hB => (if_neg (π.nonempty_of_mem_parts hB).card_pos.ne').symm

/-- The function of the inverse of a multiplicative function `F` with `F_n(0̂, 0̂)` invertible:
`g(n) = F_n(0̂, 0̂)⁻¹ (δ_{n1} - ∑_{π ≠ 0̂} F_n(0̂, π) g(#π))`, the recursion expressing
`(F G)_n(0̂, 1̂) = δ_{n1}`. -/
noncomputable def multiplicativeInvFun (F : PartitionIncidence K) (n : ℕ) : K :=
  Ring.inverse (F n ⊥ ⊥) * ((if n = 1 then 1 else 0) -
    ∑ π : SetPartitionLattice n,
      if _h : #π.parts < n then F n ⊥ π * multiplicativeInvFun F #π.parts else 0)
termination_by n
decreasing_by assumption

omit [Algebra ℚ K] in
/-- A sum over the partitions of `[n]` splits as the term at `0̂` plus the sum over the partitions
with fewer than `n` blocks. -/
theorem sum_eq_apply_bot_add (n : ℕ) (x : SetPartitionLattice n → K) :
    ∑ π, x π = x ⊥ + ∑ π : SetPartitionLattice n, if #π.parts < n then x π else 0 := by
  have hx : ∀ π : SetPartitionLattice n,
      x π = (if π = ⊥ then x π else 0) + if #π.parts < n then x π else 0 := by
    intro π
    by_cases hπ : π = ⊥
    · subst hπ
      rw [if_pos rfl, Finpartition.card_bot, card_univ, Fintype.card_fin, if_neg (lt_irrefl n),
        add_zero]
    · have := card_parts_lt_of_ne_bot hπ
      rw [card_univ, Fintype.card_fin] at this
      rw [if_neg hπ, if_pos this, zero_add]
  rw [sum_congr rfl fun π _ => hx π, sum_add_distrib, sum_ite_eq' univ ⊥ x, if_pos (mem_univ _)]

/-- Proposition 5.1.12: the inverse of an invertible multiplicative function is multiplicative. -/
@[enumerative_combinatorics "prop_5_1_12"]
theorem isPartitionMultiplicative_inv (u : (PartitionIncidence K)ˣ)
    (hu : IsPartitionMultiplicative (u : PartitionIncidence K)) :
    IsPartitionMultiplicative (↑u⁻¹ : PartitionIncidence K) := by
  set F : PartitionIncidence K := ↑u with hFdef
  have hunit : ∀ n, IsUnit (F n ⊥ ⊥) := fun n =>
    (isUnit_incidenceAlgebra_iff _).1 (Pi.isUnit_iff.1 u.isUnit n) ⊥
  set G := multiplicativeOfFun (multiplicativeInvFun F)
  have hG := isPartitionMultiplicativeWith_multiplicativeOfFun (multiplicativeInvFun F)
  have hFG : F * G = 1 := by
    refine bijOn_multiplicativeEGF.injOn ⟨_, isPartitionMultiplicativeWith_mul F G hu ⟨_, hG⟩⟩
      ⟨_, isPartitionMultiplicativeWith_one⟩ ?_
    unfold multiplicativeEGF
    congr 1
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    rw [if_neg hn.ne', if_neg hn.ne',
      IsPartitionMultiplicativeWith.apply_bot_top isPartitionMultiplicativeWith_one hn,
      Pi.mul_apply, IncidenceAlgebra.mul_apply, Icc_bot_top,
      sum_congr rfl fun π _ => by rw [IsPartitionMultiplicativeWith.apply_top hG hn π],
      sum_eq_apply_bot_add, Finpartition.card_bot, card_univ, Fintype.card_fin,
      multiplicativeInvFun]
    simp only [dite_eq_ite]
    rw [← mul_assoc, Ring.mul_inverse_cancel _ (hunit n), one_mul, sub_add_cancel]
  have hinv : (↑u⁻¹ : PartitionIncidence K) = G := by
    calc (↑u⁻¹ : PartitionIncidence K) = ↑u⁻¹ * (F * G) := by rw [hFG, mul_one]
      _ = G := u.inv_mul_cancel_left G
  rw [hinv]
  exact ⟨_, hG⟩

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset PowerSeries

section Multiplicative

variable {K : Type*} [CommRing K]

open Classical in
/-- The zeta function `ζ = (ζ_1, ζ_2, …)` is multiplicative with `ζ(n) = 1` (p. 7); in particular
multiplicative functions exist. -/
@[enumerative_combinatorics "lem_5_1_p7_zeta_multiplicative"]
theorem isPartitionMultiplicativeWith_zeta :
    IsPartitionMultiplicativeWith (fun n => IncidenceAlgebra.zeta K (α := SetPartitionLattice n))
      (fun _ => 1) := by
  intro n σ π h
  simp [IncidenceAlgebra.zeta_apply, h]

end Multiplicative

end EnumerativeCombinatorics
