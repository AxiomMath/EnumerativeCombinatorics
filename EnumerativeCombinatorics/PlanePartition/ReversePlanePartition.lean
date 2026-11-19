/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.PlanePartition.HookContent

/-!
# Reverse plane partitions

Section 7.22 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), "Reverse Plane
Partitions and the Hillman-Grassl Correspondence", pp. 378-382: weak reverse plane partitions of
a shape `λ` (p. 379), their bijection with the weak semistandard tableaux of shape `λ` (proof of
Theorem 7.22.1, p. 380), and the hook-product generating function of Theorem 7.22.1 ((7.112),
pp. 379-380), for weak reverse plane partitions and for those with all entries positive.

## Conventions

* Shapes are Mathlib's `YoungDiagram`, rows and columns `0`-indexed: the book's entry `π_{ij}` is
  `π.entry (i - 1) (j - 1)`.
* A weak SSYT (an SSYT in which `0` may be a part, p. 379) is Mathlib's
  `SemistandardYoungTableau μ`, whose entries lie in `ℕ`. The book's `π_{ij} = a_{ij} - i + 1`
  reads `π.entry i j = T i j - i` with `0`-indexed rows.
* The quotient `1 / ∏_{u ∈ λ} [h(u)]` with `[k] = 1 - q^k` is stated as the product of the
  generating function with `∏_{u ∈ λ} (1 - q^{h(u)})` being `1`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

noncomputable section

/-! ### Weak reverse plane partitions (p. 379) -/

namespace WeakRPP

variable {μ : YoungDiagram}

end WeakRPP

/-! ### The bijection `a_{ij} ↦ a_{ij} - i` -/

/-- Going down a column of a semistandard tableau, entries increase by at least the number of
rows passed. -/
theorem ssyt_entry_add_le_entry {μ : YoungDiagram}
    (T : SemistandardYoungTableau μ) (i j : ℕ) :
    ∀ d : ℕ, (i + d, j) ∈ μ → T i j + d ≤ T (i + d) j := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro h
    have h' : (i + d, j) ∈ μ := μ.up_left_mem (by omega) le_rfl h
    have := T.col_strict (show i + d < i + (d + 1) by omega) h
    have := ih h'
    omega

/-- An entry of a semistandard tableau in row `i` is at least `i`. -/
theorem ssyt_row_le_entry {μ : YoungDiagram}
    (T : SemistandardYoungTableau μ) {i j : ℕ} (h : (i, j) ∈ μ) : i ≤ T i j := by
  have := ssyt_entry_add_le_entry T 0 j i (by simpa using h)
  simp at this
  omega

/-- The weak reverse plane partition `π_{ij} = a_{ij} - i` of a weak SSYT `T = (a_{ij})`. -/
def ssytToWeakRPP {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    WeakRPP μ where
  entry i j := if (i, j) ∈ μ then T i j - i else 0
  row_weak {i j₁ j₂} hj h := by
    have h₁ : (i, j₁) ∈ μ := μ.up_left_mem le_rfl hj.le h
    simp only [h, h₁, if_true]
    have := T.row_weak hj h
    omega
  col_weak {i₁ i₂ j} hi h := by
    have h₁ : (i₁, j) ∈ μ := μ.up_left_mem hi.le le_rfl h
    simp only [h, h₁, if_true]
    have := ssyt_entry_add_le_entry T i₁ j (i₂ - i₁) (by rwa [Nat.add_sub_cancel' hi.le])
    rw [Nat.add_sub_cancel' hi.le] at this
    omega
  zeros {i j} h := by simp [h]

/-- The weak SSYT `a_{ij} = π_{ij} + i` of a weak reverse plane partition `π`. -/
def WeakRPP.toSSYT {μ : YoungDiagram} (π : WeakRPP μ) : SemistandardYoungTableau μ where
  entry i j := if (i, j) ∈ μ then π.entry i j + i else 0
  row_weak' {i j₁ j₂} hj h := by
    have h₁ : (i, j₁) ∈ μ := μ.up_left_mem le_rfl hj.le h
    simp only [h, h₁, if_true]
    have := π.row_weak hj h
    omega
  col_strict' {i₁ i₂ j} hi h := by
    have h₁ : (i₁, j) ∈ μ := μ.up_left_mem hi.le le_rfl h
    simp only [h, h₁, if_true]
    have := π.col_weak hi h
    omega
  zeros' {i j} h := by simp [h]

/-- The correspondence of the proof of Theorem 7.22.1 as an equivalence. -/
def ssytEquivWeakRPP (μ : YoungDiagram) : SemistandardYoungTableau μ ≃ WeakRPP μ where
  toFun T := ssytToWeakRPP T
  invFun π := π.toSSYT
  left_inv T := by
    ext i j
    by_cases h : (i, j) ∈ μ
    · have := ssyt_row_le_entry T h
      change (if (i, j) ∈ μ then (if (i, j) ∈ μ then T i j - i else 0) + i else 0) = T i j
      simp only [h, if_true]
      omega
    · change (if (i, j) ∈ μ then _ else 0) = T i j
      simp [h, T.zeros h]
  right_inv π := by
    ext i j
    by_cases h : (i, j) ∈ μ
    · change (if (i, j) ∈ μ then (if (i, j) ∈ μ then π.entry i j + i else 0) - i else 0) =
        π.entry i j
      simp [h]
    · change (if (i, j) ∈ μ then _ else 0) = π.entry i j
      simp [h, π.zeros h]

/-- On a cell `(i, j)` of `μ`, the weak reverse plane partition of `T` has entry `T(i, j) - i`. -/
theorem ssytEquivWeakRPP_entry {μ : YoungDiagram} (T : SemistandardYoungTableau μ) {i j : ℕ}
    (h : (i, j) ∈ μ) : (ssytEquivWeakRPP μ T).entry i j + i = T i j := by
  change (ssytToWeakRPP T).entry i j + i = T i j
  change (if (i, j) ∈ μ then T i j - i else 0) + i = T i j
  have := ssyt_row_le_entry T h
  simp only [h, if_true]
  omega

/-- The size of the weak reverse plane partition of `T`, plus `b(μ) = ∑ᵢ i μᵢ`, is the entry
sum of `T`. -/
theorem ssytEquivWeakRPP_size {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    (ssytEquivWeakRPP μ T).size + rowIndexSum μ = ∑ c ∈ μ.cells, T c.1 c.2 := by
  rw [WeakRPP.size, rowIndexSum, ← sum_add_distrib]
  refine sum_congr rfl fun c hc => ?_
  exact ssytEquivWeakRPP_entry T (by simpa using hc)

/-! ### Theorem 7.22.1 -/

/-- The correspondence of the proof of Theorem 7.22.1 (p. 380): `T = (a_{ij}) ↦ π`,
`π_{ij} = a_{ij} - i + 1`, is a bijection from the weak SSYT of shape `μ` (Mathlib's
`SemistandardYoungTableau μ`, entries in `ℕ`) onto the weak reverse plane partitions of shape
`μ`, with `|π| = |T| - b(λ)`. With `0`-indexed rows the entry formula reads
`π_{ij} + i = a_{ij}`. -/
@[enumerative_combinatorics "lem_7_22_p380_weakRPP_equiv_ssyt"]
theorem exists_equiv_ssyt_weakRPP (μ : YoungDiagram) :
    ∃ e : SemistandardYoungTableau μ ≃ WeakRPP μ, ∀ T : SemistandardYoungTableau μ,
      (∀ c ∈ μ.cells, (e T).entry c.1 c.2 + c.1 = T c.1 c.2) ∧
        (e T).size + rowIndexSum μ = ∑ c ∈ μ.cells, T c.1 c.2 :=
  ⟨ssytEquivWeakRPP μ, fun T =>
    ⟨fun c hc => ssytEquivWeakRPP_entry T (by simpa using hc), ssytEquivWeakRPP_size T⟩⟩

/-! ### Counting -/

/-- There are finitely many weak reverse plane partitions of shape `μ` and size at most `k`. -/
theorem finite_weakRPP_size_le (μ : YoungDiagram) (k : ℕ) :
    Finite {π : WeakRPP μ // π.size ≤ k} := by
  refine Finite.of_injective (β := μ.cells → Fin (k + 1))
    (fun π c => ⟨π.1.entry c.1.1 c.1.2, ?_⟩) ?_
  · have h₁ := Finset.single_le_sum (f := fun c : ℕ × ℕ => π.1.entry c.1 c.2)
      (fun _ _ => Nat.zero_le _) c.2
    have h₂ := π.2
    unfold WeakRPP.size at h₂
    omega
  · intro π π' h
    apply Subtype.ext
    ext i j
    by_cases hij : (i, j) ∈ μ
    · have := congrArg Fin.val (congrFun h ⟨(i, j), by simpa using hij⟩)
      simpa using this
    · rw [π.1.zeros hij, π'.1.zeros hij]

/-- The number of weak SSYT of shape `μ` and entry sum `n` is the number of weak reverse plane
partitions `π` of shape `μ` with `|π| + b(μ) = n`. -/
def ssytSumEquiv (μ : YoungDiagram) (n : ℕ) :
    {T : SemistandardYoungTableau μ // ∑ c ∈ μ.cells, T c.1 c.2 = n} ≃
      {π : WeakRPP μ // π.size + rowIndexSum μ = n} :=
  Equiv.subtypeEquiv (ssytEquivWeakRPP μ) fun T => by rw [ssytEquivWeakRPP_size]

/-- The tableaux of shape `μ` with entry sum `n` are as many as the weak reverse plane
partitions of shape `μ` and size `n - b(μ)`. -/
theorem card_ssyt_sum_eq (μ : YoungDiagram) (n : ℕ) :
    Nat.card {T : SemistandardYoungTableau μ // ∑ c ∈ μ.cells, T c.1 c.2 = n} =
      Nat.card {π : WeakRPP μ // π.size + rowIndexSum μ = n} :=
  Nat.card_congr (ssytSumEquiv μ n)

/-- There are finitely many tableaux of shape `μ` with a given entry sum. -/
theorem finite_ssyt_sum_eq (μ : YoungDiagram) (n : ℕ) :
    Finite {T : SemistandardYoungTableau μ // ∑ c ∈ μ.cells, T c.1 c.2 = n} := by
  have := finite_weakRPP_size_le μ n
  have : Finite {π : WeakRPP μ // π.size + rowIndexSum μ = n} := by
    refine Finite.of_injective (β := {π : WeakRPP μ // π.size ≤ n})
      (fun π => ⟨π.1, by have := π.2; omega⟩) ?_
    intro π π' h
    apply Subtype.ext
    simpa using congrArg Subtype.val h
  exact Finite.of_equiv _ (ssytSumEquiv μ n).symm

/-- The type of a tableau as a finitely supported function. -/
def tabContentFinsupp {μ : YoungDiagram} (T : SemistandardYoungTableau μ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (μ.cells.image fun c => T c.1 c.2) (tabContent T) fun a ha => by
    classical
    obtain ⟨c, hc⟩ := Finset.card_ne_zero.mp ha
    rw [Finset.mem_filter] at hc
    exact Finset.mem_image.mpr ⟨c, hc.1, hc.2⟩

/-- `tabContentFinsupp T` agrees with the type `tabContent T` of `T` pointwise. -/
theorem tabContentFinsupp_apply {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (a : ℕ) :
    tabContentFinsupp T a = tabContent T a := rfl

/-- The weight `∑ i α_i` of the type `α` of `T` is the entry sum of `T`. -/
theorem sum_tabContentFinsupp {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    ((tabContentFinsupp T).sum fun i e => i * e) = ∑ c ∈ μ.cells, T c.1 c.2 := by
  classical
  rw [tabContentFinsupp, Finsupp.onFinset_sum _ (fun _ => mul_zero _),
    Finset.sum_comp (fun b => b) (fun c : ℕ × ℕ => T c.1 c.2)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_eq_mul, mul_comm, tabContent]

/-- The coefficient of `q^k` in `s_λ(1, q, q², …)` is the number of weak SSYT of shape `λ` and
entry sum `k`. -/
theorem coeff_principalSpecialization_schurFun_eq_card (R : Type*) [CommRing R]
    (μ : YoungDiagram) (k : ℕ) :
    PowerSeries.coeff k (principalSpecialization R (schurFun R μ)) =
      (Nat.card {T : SemistandardYoungTableau μ // ∑ c ∈ μ.cells, T c.1 c.2 = k} : R) := by
  classical
  set A : Set (SemistandardYoungTableau μ) := {T | ∑ c ∈ μ.cells, T c.1 c.2 = k} with hAdef
  have hA : A.Finite := by
    have := finite_ssyt_sum_eq μ k
    exact Set.finite_coe_iff.mp this
  have hkostka : ∀ d, kostka μ d = Nat.card {T // tabContentFinsupp T = d} := fun d =>
    Nat.card_congr <| Equiv.subtypeEquivRight fun T => by
      simp [Finsupp.ext_iff, tabContentFinsupp_apply]
  have hmem : ∀ T d, tabContentFinsupp T = d → (d.sum fun i e => i * e) = k → T ∈ A := by
    intro T d hT hd
    subst hT
    rw [sum_tabContentFinsupp] at hd
    exact hd
  rw [principalSpecialization, PowerSeries.coeff_mk,
    finsum_eq_sum_of_support_subset _ (s := hA.toFinset.image tabContentFinsupp) ?_]
  · calc ∑ d ∈ hA.toFinset.image tabContentFinsupp,
          (if (d.sum fun i e => i * e) = k then MvPowerSeries.coeff d (schurFun R μ) else 0)
        = ∑ d ∈ hA.toFinset.image tabContentFinsupp,
          (({T ∈ hA.toFinset | tabContentFinsupp T = d}.card : ℕ) : R) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          obtain ⟨T₀, hT₀, rfl⟩ := Finset.mem_image.mp hd
          have hw : ((tabContentFinsupp T₀).sum fun i e => i * e) = k := by
            rw [sum_tabContentFinsupp]
            simpa [hAdef] using hT₀
          rw [if_pos hw]
          change (kostka μ _ : R) = _
          rw [hkostka, ← Nat.card_eq_finsetCard]
          congr 1
          refine Nat.card_congr (Equiv.subtypeEquivRight fun T => ?_)
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
          constructor
          · intro h
            exact ⟨hmem T _ h hw, h⟩
          · exact fun h => h.2
      _ = (hA.toFinset.card : R) := by
          rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_image]
      _ = _ := by
          rw [← Nat.card_eq_card_finite_toFinset hA]
          rfl
  · intro d hd
    rw [Function.mem_support] at hd
    split_ifs at hd with hw
    · change (kostka μ d : R) ≠ 0 at hd
      have hne : kostka μ d ≠ 0 := fun h => hd (by rw [h, Nat.cast_zero])
      rw [hkostka] at hne
      obtain ⟨⟨T, hT⟩⟩ := (Nat.card_ne_zero.mp hne).1
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨T, (Set.Finite.mem_toFinset hA).mpr (hmem T d hT hw), hT⟩)
    · exact absurd rfl hd

/-- `q^{b(λ)} ∑_π q^{|π|}` is the generating function of the weak SSYT of shape `λ` by entry
sum. -/
theorem X_pow_rowIndexSum_mul_weakRPPGenFun (R : Type*) [CommRing R] (μ : YoungDiagram) :
    PowerSeries.X ^ rowIndexSum μ * weakRPPGenFun R μ =
      PowerSeries.mk fun n =>
        (Nat.card {T : SemistandardYoungTableau μ // ∑ c ∈ μ.cells, T c.1 c.2 = n} : R) := by
  ext n
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, card_ssyt_sum_eq]
  split_ifs with h
  · rw [weakRPPGenFun, PowerSeries.coeff_mk]
    exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun π => by omega))
  · have : IsEmpty {π : WeakRPP μ // π.size + rowIndexSum μ = n} :=
      ⟨fun π => by have := π.2; omega⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

/-- `∏_{u ∈ μ} (1 - q^{h(u)})` has constant coefficient `1`. -/
theorem constantCoeff_prod_one_sub_X_pow_hookLength (R : Type*) [CommRing R]
    (μ : YoungDiagram) :
    PowerSeries.constantCoeff
      (∏ c ∈ μ.cells, (1 - PowerSeries.X ^ hookLength μ c : PowerSeries R)) = 1 := by
  rw [map_prod]
  refine Finset.prod_eq_one fun c hc => ?_
  rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X,
    zero_pow (by have := one_le_hookLength hc; omega), sub_zero]

/-- Theorem 7.22.1(a) over `ℚ`: `(∑_π q^{|π|}) ∏_{u ∈ μ} (1 - q^{h(u)}) = 1`. -/
theorem weakRPPGenFun_mul_prod_rat (μ : YoungDiagram) :
    weakRPPGenFun ℚ μ * ∏ c ∈ μ.cells, (1 - PowerSeries.X ^ hookLength μ c) = 1 := by
  have hX : (PowerSeries.X ^ rowIndexSum μ : PowerSeries ℚ) ≠ 0 :=
    pow_ne_zero _ PowerSeries.X_ne_zero
  have hS : PowerSeries.X ^ rowIndexSum μ * weakRPPGenFun ℚ μ =
      principalSpecialization ℚ (schurFun ℚ μ) := by
    rw [X_pow_rowIndexSum_mul_weakRPPGenFun]
    ext n
    rw [PowerSeries.coeff_mk, coeff_principalSpecialization_schurFun_eq_card]
  rw [principalSpecialization_schurFun] at hS
  refine mul_left_cancel₀ hX ?_
  rw [← mul_assoc, hS, mul_assoc, PowerSeries.inv_mul_cancel _
    (by rw [constantCoeff_prod_one_sub_X_pow_hookLength]; exact one_ne_zero), mul_one]

/-- The generating function of weak reverse plane partitions over `R` is the image of the one
over `ℤ`. -/
theorem weakRPPGenFun_eq_map (R : Type*) [CommRing R] (μ : YoungDiagram) :
    weakRPPGenFun R μ = PowerSeries.map (Int.castRingHom R) (weakRPPGenFun ℤ μ) := by
  ext n
  simp [weakRPPGenFun]

/-- `∏_{u ∈ μ} (1 - q^{h(u)})` over `R` is the image of the one over `ℤ`. -/
theorem prod_one_sub_X_pow_hookLength_eq_map (R : Type*) [CommRing R] (μ : YoungDiagram) :
    ∏ c ∈ μ.cells, (1 - PowerSeries.X ^ hookLength μ c : PowerSeries R) =
      PowerSeries.map (Int.castRingHom R)
        (∏ c ∈ μ.cells, (1 - PowerSeries.X ^ hookLength μ c : PowerSeries ℤ)) := by
  simp [map_prod]

/-- Theorem 7.22.1, (7.112) (pp. 379-380): `∑_π q^{|π|} = 1 / ∏_{u ∈ λ} (1 - q^{h(u)})`, the sum
over the weak reverse plane partitions `π` of shape `λ`, stated as a product equal to `1`. -/
@[enumerative_combinatorics "thm_7_22_1a"]
theorem weakRPPGenFun_mul_prod_one_sub_X_pow_hookLength (R : Type*) [CommRing R]
    (μ : YoungDiagram) :
    weakRPPGenFun R μ * ∏ c ∈ μ.cells, (1 - PowerSeries.X ^ hookLength μ c) = 1 := by
  have hℤ : weakRPPGenFun ℤ μ * ∏ c ∈ μ.cells, (1 - PowerSeries.X ^ hookLength μ c) = 1 := by
    apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_mul, ← weakRPPGenFun_eq_map, ← prod_one_sub_X_pow_hookLength_eq_map, map_one]
    exact weakRPPGenFun_mul_prod_rat μ
  rw [weakRPPGenFun_eq_map, prod_one_sub_X_pow_hookLength_eq_map, ← map_mul, hℤ, map_one]

/-! ### Reverse plane partitions with positive entries -/

/-- Add `1` to every entry of a weak reverse plane partition on the cells of its shape. -/
def WeakRPP.addOne {μ : YoungDiagram} (π : WeakRPP μ) : WeakRPP μ where
  entry i j := if (i, j) ∈ μ then π.entry i j + 1 else 0
  row_weak {i j₁ j₂} hj h := by
    have h₁ : (i, j₁) ∈ μ := μ.up_left_mem le_rfl hj.le h
    simp only [h, h₁, if_true]
    have := π.row_weak hj h
    omega
  col_weak {i₁ i₂ j} hi h := by
    have h₁ : (i₁, j) ∈ μ := μ.up_left_mem hi.le le_rfl h
    simp only [h, h₁, if_true]
    have := π.col_weak hi h
    omega
  zeros {i j} h := by simp [h]

/-- Subtract `1` from every entry of a weak reverse plane partition on the cells of its
shape. -/
def WeakRPP.subOne {μ : YoungDiagram} (π : WeakRPP μ) : WeakRPP μ where
  entry i j := if (i, j) ∈ μ then π.entry i j - 1 else 0
  row_weak {i j₁ j₂} hj h := by
    have h₁ : (i, j₁) ∈ μ := μ.up_left_mem le_rfl hj.le h
    simp only [h, h₁, if_true]
    have := π.row_weak hj h
    omega
  col_weak {i₁ i₂ j} hi h := by
    have h₁ : (i₁, j) ∈ μ := μ.up_left_mem hi.le le_rfl h
    simp only [h, h₁, if_true]
    have := π.col_weak hi h
    omega
  zeros {i j} h := by simp [h]

/-- Adding `1` to every entry increases the size by the number of cells of `μ`. -/
theorem WeakRPP.size_addOne {μ : YoungDiagram} (π : WeakRPP μ) :
    π.addOne.size = π.size + μ.cells.card := by
  rw [WeakRPP.size, WeakRPP.size, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have h : (c.1, c.2) ∈ μ := by simpa using hc
  change (if (c.1, c.2) ∈ μ then π.entry c.1 c.2 + 1 else 0) = _
  rw [if_pos h]

/-- If every entry on the cells of `μ` is positive, subtracting `1` and adding it back gives
`π`. -/
theorem WeakRPP.addOne_subOne {μ : YoungDiagram} (π : WeakRPP μ)
    (hπ : ∀ c ∈ μ.cells, 0 < π.entry c.1 c.2) : π.subOne.addOne = π := by
  ext i j
  change (if (i, j) ∈ μ then (if (i, j) ∈ μ then π.entry i j - 1 else 0) + 1 else 0) = _
  by_cases h : (i, j) ∈ μ
  · have : 0 < π.entry i j := hπ (i, j) (by simpa using h)
    simp only [h, if_true]
    omega
  · rw [if_neg h, π.zeros h]

/-- Adding `1` to every entry is injective. -/
theorem WeakRPP.addOne_injective {μ : YoungDiagram} :
    Function.Injective (WeakRPP.addOne (μ := μ)) := by
  intro π π' hπ
  ext i j
  by_cases h : (i, j) ∈ μ
  · have := congrArg (fun ρ : WeakRPP μ => ρ.entry i j) hπ
    change (if (i, j) ∈ μ then π.entry i j + 1 else 0) =
      (if (i, j) ∈ μ then π'.entry i j + 1 else 0) at this
    simp only [h, if_true] at this
    omega
  · rw [π.zeros h, π'.zeros h]

/-- A reverse plane partition with positive entries on the cells of `μ` has size at least the
number of cells. -/
theorem card_cells_le_size {μ : YoungDiagram} (π : WeakRPP μ)
    (hπ : ∀ c ∈ μ.cells, 0 < π.entry c.1 c.2) : μ.cells.card ≤ π.size := by
  rw [Finset.card_eq_sum_ones, WeakRPP.size]
  exact Finset.sum_le_sum hπ

/-- `∑_π q^{|π|}` over the reverse plane partitions with positive entries is
`q^{|λ|} ∑_π q^{|π|}` over the weak ones. -/
theorem rppGenFun_eq_X_pow_mul_weakRPPGenFun (R : Type*) [CommRing R] (μ : YoungDiagram) :
    rppGenFun R μ = PowerSeries.X ^ μ.cells.card * weakRPPGenFun R μ := by
  ext n
  rw [PowerSeries.coeff_X_pow_mul', rppGenFun, PowerSeries.coeff_mk]
  split_ifs with h
  · rw [weakRPPGenFun, PowerSeries.coeff_mk]
    refine congrArg Nat.cast (Nat.card_congr (Equiv.ofBijective
      (fun π : {π : WeakRPP μ // π.size = n - μ.cells.card} =>
        (⟨π.1.addOne, fun c hc => ?_, by rw [WeakRPP.size_addOne, π.2]; omega⟩ :
          {π : WeakRPP μ // (∀ c ∈ μ.cells, 0 < π.entry c.1 c.2) ∧ π.size = n})) ⟨?_, ?_⟩).symm)
    · have h' : (c.1, c.2) ∈ μ := by simpa using hc
      change 0 < (if (c.1, c.2) ∈ μ then π.1.entry c.1 c.2 + 1 else 0)
      rw [if_pos h']
      omega
    · intro π π' hπ
      exact Subtype.ext (WeakRPP.addOne_injective (congrArg Subtype.val hπ))
    · rintro ⟨π, hπ, hs⟩
      have hsub := WeakRPP.addOne_subOne π hπ
      refine ⟨⟨π.subOne, ?_⟩, Subtype.ext hsub⟩
      have := WeakRPP.size_addOne π.subOne
      rw [hsub] at this
      omega
  · have : IsEmpty
        {π : WeakRPP μ // (∀ c ∈ μ.cells, 0 < π.entry c.1 c.2) ∧ π.size = n} :=
      ⟨fun π => by have := card_cells_le_size π.1 π.2.1; have := π.2.2; omega⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

/-- Theorem 7.22.1, the parenthetical of p. 380: for reverse plane partitions with all entries
positive, `∑_π q^{|π|} = q^{|λ|} / ∏_{u ∈ λ} (1 - q^{h(u)})`, stated as a product. -/
@[enumerative_combinatorics "thm_7_22_1b"]
theorem rppGenFun_mul_prod_one_sub_X_pow_hookLength (R : Type*) [CommRing R]
    (μ : YoungDiagram) :
    rppGenFun R μ * ∏ c ∈ μ.cells, (1 - PowerSeries.X ^ hookLength μ c) =
      PowerSeries.X ^ μ.cells.card := by
  rw [rppGenFun_eq_X_pow_mul_weakRPPGenFun, mul_assoc,
    weakRPPGenFun_mul_prod_one_sub_X_pow_hookLength, mul_one]

end

end EnumerativeCombinatorics
