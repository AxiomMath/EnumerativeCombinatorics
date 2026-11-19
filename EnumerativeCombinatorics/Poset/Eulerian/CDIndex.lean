/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Permutation.CDIndex.BetaDescent
public import EnumerativeCombinatorics.Poset.Lattice.Basic
public import EnumerativeCombinatorics.Poset.Eulerian.Basic
public import EnumerativeCombinatorics.Poset.MaximalChain
public import EnumerativeCombinatorics.Poset.Graded
public import EnumerativeCombinatorics.Poset.Eulerian.ABIndex

/-!
# The `cd`-index of an Eulerian poset

Stanley, *Enumerative Combinatorics* Vol. 1, Section 3.17, pp. 359-361: the `ab`-index
`Ψ_P(a + b, b)` in terms of the flag `f`-vector, Theorem 3.17.1 (the `ab`-index of an Eulerian
poset is a polynomial in `c = a + b` and `d = ab + ba`) with the steps of its proof, the chain
formula (3.80) and the recursions (3.81)-(3.83), the uniqueness and homogeneity of the
`cd`-index, and the number of `cd`-words of a given weight.

Write `θ` for the substitution `c ↦ a + b`, `d ↦ ab + ba` from `ℤ⟨c,d⟩` to `ℤ⟨a,b⟩`. Comparing
coefficients on words in `θ(P) = P₀ + a (θ ∂_c P + b θ ∂_d P) + b (θ ∂_c P + a θ ∂_d P)` expresses
the coefficients of `θ(∂_c P)` and `θ(∂_d P)` through those of `θ(P)`. By induction on words this
gives two transfer principles:

* if `θ(P)` is homogeneous of degree `N` in `a, b`, then `P` is an integer combination of the
  `cd`-words of weight `N` (`deg c = 1`, `deg d = 2`);
* if every coefficient of `θ(P)` is divisible by `k`, so is every coefficient of `P`; hence the
  image of `θ` is saturated in `ℤ⟨a,b⟩`.

We also characterise the `cd`-words of weight `k` by their weight, show that the `ab`-index
of a poset graded of rank `n` is homogeneous of degree `n - 1`, and prove the invariance of the
flag vectors and of the `ab`-index under order isomorphisms, the additivity of interval lengths in
a finite graded poset, and the identity `θ(c² - 2d) = (a - b)²`.

## Main results

* `mem_cdWordsOfWeight_iff`: `w` is a `cd`-word of weight `k` iff `cdWeight w = k`.
* `eq_sum_cdWordsOfWeight_of_coeffW_cdSubst`: a `cd`-polynomial whose image is
  homogeneous of degree `N` is a combination of the `cd`-words of weight `N`.
* `exists_cdSubst_eq_of_cdSubst_eq_smul`: the image of `θ` is saturated.
* `coeffW_posetABIndex_eq_zero`: the `ab`-index of a poset graded of rank `n` has no
  word of length other than `n - 1`.
* `posetABIndex_eq_of_orderIso`: isomorphic posets with `0̂, 1̂` have the same `ab`-index.
* `intervalLength_add_intervalLength`: `ℓ(s,t) + ℓ(t,u) = ℓ(s,u)` for `s ≤ t ≤ u` in a finite
  graded poset.
* `cdSubst_c_sq_sub_two_d`: `θ(c² - 2d) = (a - b)²`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Vol. 1*, Section 3.17][stanley2012]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset FreeAlgebra

section Coeff

variable {R X : Type*} [CommSemiring R]

/-- The coefficient of a word in `r • P` is `r` times its coefficient in `P`. -/
theorem coeffW_smul (r : R) (P : FreeAlgebra R X) (m : List X) :
    coeffW (r • P) m = r * coeffW P m := by
  simp [coeffW]

/-- The coefficient of a word in a finite sum is the sum of the coefficients. -/
theorem coeffW_sum {ι : Type*} (s : Finset ι) (f : ι → FreeAlgebra R X) (m : List X) :
    coeffW (∑ i ∈ s, f i) m = ∑ i ∈ s, coeffW (f i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, coeffW_add, ih]

/-- The coefficient of the word `m` in the monomial of the word `l` is `1` if `l = m` and `0`
otherwise. -/
theorem coeffW_prod_map_ι [DecidableEq X] (l m : List X) :
    coeffW (l.map (ι R)).prod m = if l = m then 1 else 0 := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => simpa using coeffW_algebraMap_nil (R := R) (X := X) 1
    | cons y m => simpa using coeffW_algebraMap_cons (R := R) (X := X) 1 y m
  | cons x l ih =>
    cases m with
    | nil => simp [coeffW_ι_mul_nil]
    | cons y m =>
      rw [List.map_cons, List.prod_cons, coeffW_ι_mul_cons, ih]
      by_cases hxy : x = y <;> by_cases hlm : l = m <;> simp [hxy, hlm]

end Coeff

/-- The coefficient of a word in `k • P` (the `ℤ`-module structure) is `k` times its coefficient
in `P`. -/
theorem coeffW_zsmul {X : Type*} (k : ℤ) (P : FreeAlgebra ℤ X) (m : List X) :
    coeffW (k • P) m = k * coeffW P m :=
  coeffW_smul k P m

/-- The coefficient of the `cd`-word `w` in the `cd`-monomial of `v` is `1` if `v = w` and `0`
otherwise. -/
theorem coeffW_cdMonomial (v w : List CDLetter) :
    coeffW (cdMonomial v) w = if v = w then 1 else 0 :=
  coeffW_prod_map_ι v w

/-! ### `cd`-words of a given weight -/

/-- The empty word has weight `0`. -/
@[simp]
theorem cdWeight_nil : cdWeight [] = 0 := rfl

/-- Prepending the letter `c` increases the weight of a word by `1`. -/
@[simp]
theorem cdWeight_cons_c (w : List CDLetter) : cdWeight (.c :: w) = cdWeight w + 1 := by
  simp [cdWeight, add_comm]

/-- Prepending the letter `d` increases the weight of a word by `2`. -/
@[simp]
theorem cdWeight_cons_d (w : List CDLetter) : cdWeight (.d :: w) = cdWeight w + 2 := by
  simp [cdWeight, add_comm]

/-- The `cd`-words of weight `k` are exactly the words `w` with `cdWeight w = k`. -/
theorem mem_cdWordsOfWeight_iff {k : ℕ} {w : List CDLetter} :
    w ∈ cdWordsOfWeight k ↔ cdWeight w = k := by
  induction w generalizing k with
  | nil =>
    rcases k with _ | _ | k <;> simp [cdWordsOfWeight]
  | cons x w ih =>
    rcases k with _ | _ | k
    · cases x <;> simp [cdWordsOfWeight]
    · cases x
      · simp only [cdWordsOfWeight, mem_singleton, List.cons.injEq, true_and, cdWeight_cons_c,
          Nat.add_eq_right]
        rw [← ih]
        simp [cdWordsOfWeight]
      · simp [cdWordsOfWeight]
    · cases x
      · simp [cdWordsOfWeight, ih]
      · simp [cdWordsOfWeight, ih]

/-! ### Coefficients of `θ(∂_c P)` and `θ(∂_d P)` -/

/-- The coefficient of `m` in `θ(∂_d P)` is `[abm] θ(P) - [bbm] θ(P)`. -/
theorem coeffW_cdSubst_lDeriv_d (P : FreeAlgebra ℤ CDLetter) (m : List ABLetter) :
    coeffW (cdSubst (lDeriv .d P)) m =
      coeffW (cdSubst P) (.a :: .b :: m) - coeffW (cdSubst P) (.b :: .b :: m) := by
  rw [cdSubst_eq_decomp P]
  simp only [coeffW_add, coeffW_ι_mul_cons, coeffW_algebraMap_cons, if_true, reduceCtorEq,
    if_false]
  abel

/-- The coefficient of `m` in `θ(∂_c P)` is `[am] θ(P) - [m] (b θ(∂_d P))`. -/
theorem coeffW_cdSubst_lDeriv_c (P : FreeAlgebra ℤ CDLetter) (m : List ABLetter) :
    coeffW (cdSubst (lDeriv .c P)) m =
      coeffW (cdSubst P) (.a :: m) - coeffW (ι ℤ ABLetter.b * cdSubst (lDeriv .d P)) m := by
  rw [cdSubst_eq_decomp P]
  simp only [coeffW_add, coeffW_ι_mul_cons, coeffW_algebraMap_cons, if_true, reduceCtorEq,
    if_false]
  abel

/-! ### Homogeneity -/

/-- If `θ(P)` has no word of length other than `N`, then `P` has no `cd`-word of weight other
than `N`. -/
theorem coeffW_eq_zero_of_cdWeight_ne (w : List CDLetter) :
    ∀ (N : ℤ) (P : FreeAlgebra ℤ CDLetter),
      (∀ m : List ABLetter, (m.length : ℤ) ≠ N → coeffW (cdSubst P) m = 0) →
        (cdWeight w : ℤ) ≠ N → coeffW P w = 0 := by
  induction w with
  | nil =>
    intro N P h hw
    rw [← coeffW_cdSubst_nil]
    exact h [] (by simpa using hw)
  | cons x w ih =>
    intro N P h hw
    have hd : ∀ m : List ABLetter, (m.length : ℤ) ≠ N - 2 →
        coeffW (cdSubst (lDeriv .d P)) m = 0 := by
      intro m hm
      rw [coeffW_cdSubst_lDeriv_d, h _ (by simp; omega), h _ (by simp; omega), sub_zero]
    rw [← coeffW_lDeriv]
    cases x
    · refine ih (N - 1) _ (fun m hm => ?_) (by simp at hw; omega)
      rw [coeffW_cdSubst_lDeriv_c, h _ (by simp; omega), zero_sub, neg_eq_zero]
      cases m with
      | nil => exact coeffW_ι_mul_nil _ _
      | cons y m =>
        rw [coeffW_ι_mul_cons]
        split_ifs
        · exact hd m (by simp at hm; omega)
        · rfl
    · exact ih (N - 2) _ hd (by simp at hw; omega)

/-- A `cd`-polynomial whose image under `θ` has no word of length other than `N` is the
combination `∑_{w ∈ W_N} [w] P · w` of the `cd`-words of weight `N`. -/
theorem eq_sum_cdWordsOfWeight_of_coeffW_cdSubst {N : ℕ} {P : FreeAlgebra ℤ CDLetter}
    (h : ∀ m : List ABLetter, m.length ≠ N → coeffW (cdSubst P) m = 0) :
    P = ∑ w ∈ cdWordsOfWeight N, coeffW P w • cdMonomial w := by
  apply eq_of_coeffW
  intro m
  rw [coeffW_sum]
  simp_rw [coeffW_zsmul, coeffW_cdMonomial, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq']
  split_ifs with hm
  · rfl
  · refine coeffW_eq_zero_of_cdWeight_ne m N P (fun m' hm' => h m' (by exact_mod_cast hm')) ?_
    rw [mem_cdWordsOfWeight_iff] at hm
    exact_mod_cast hm

/-! ### Saturation -/

/-- If `k` divides every coefficient of `θ(P)`, it divides every coefficient of `P`. -/
theorem dvd_coeffW_of_dvd_coeffW_cdSubst {k : ℤ} (w : List CDLetter) :
    ∀ P : FreeAlgebra ℤ CDLetter, (∀ m, k ∣ coeffW (cdSubst P) m) → k ∣ coeffW P w := by
  induction w with
  | nil =>
    intro P h
    rw [← coeffW_cdSubst_nil]
    exact h []
  | cons x w ih =>
    intro P h
    have hd : ∀ m, k ∣ coeffW (cdSubst (lDeriv .d P)) m := fun m => by
      rw [coeffW_cdSubst_lDeriv_d]
      exact dvd_sub (h _) (h _)
    rw [← coeffW_lDeriv]
    cases x
    · refine ih _ fun m => ?_
      rw [coeffW_cdSubst_lDeriv_c]
      refine dvd_sub (h _) ?_
      cases m with
      | nil => rw [coeffW_ι_mul_nil]; exact dvd_zero k
      | cons y m =>
        rw [coeffW_ι_mul_cons]
        split_ifs
        · exact hd m
        · exact dvd_zero k
    · exact ih _ hd

/-- If `k` divides every coefficient of `P`, then `P = k • P'` for some `P'`. -/
theorem exists_eq_smul_of_dvd_coeffW {X : Type*} {k : ℤ} {P : FreeAlgebra ℤ X}
    (h : ∀ m, k ∣ coeffW P m) : ∃ P' : FreeAlgebra ℤ X, P = k • P' := by
  refine ⟨equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.ofCoeff
    ((equivMonoidAlgebraFreeMonoid P).coeff.mapRange (· / k) (Int.zero_ediv k))), ?_⟩
  apply eq_of_coeffW
  intro m
  rw [coeffW_zsmul]
  simp only [coeffW, AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_ofCoeff,
    Finsupp.mapRange_apply]
  exact (Int.mul_ediv_cancel' (h m)).symm

/-- The image of `θ` is saturated: if `θ(P) = k Ψ` with `k ≠ 0`, then `Ψ = θ(P')` for some
`P'`. -/
theorem exists_cdSubst_eq_of_cdSubst_eq_smul {k : ℤ} (hk : k ≠ 0) {Ψ : FreeAlgebra ℤ ABLetter}
    {P : FreeAlgebra ℤ CDLetter} (h : cdSubst P = k • Ψ) :
    ∃ P' : FreeAlgebra ℤ CDLetter, cdSubst P' = Ψ := by
  obtain ⟨P', rfl⟩ := exists_eq_smul_of_dvd_coeffW fun w =>
    dvd_coeffW_of_dvd_coeffW_cdSubst w P fun m => by rw [h, coeffW_zsmul]; exact dvd_mul_right _ _
  refine ⟨P', eq_of_coeffW fun m => mul_left_cancel₀ hk ?_⟩
  rw [← coeffW_zsmul, ← coeffW_zsmul, ← map_zsmul, h]

/-! ### Homogeneity of the `ab`-index -/

/-- The coefficient of `m` in the characteristic monomial `u_S` vanishes unless `m` has length
`n - 1`. -/
theorem coeffW_charMonomial_eq_zero {n : ℕ} (S : Finset ℕ) {m : List ABLetter}
    (hm : m.length ≠ n - 1) : coeffW (charMonomial n S) m = 0 := by
  rw [charMonomial, show (fun i => ι ℤ (if i ∈ S then ABLetter.b else ABLetter.a)) =
    ι ℤ ∘ fun i => if i ∈ S then ABLetter.b else ABLetter.a from rfl, ← List.map_map,
    coeffW_prod_map_ι, if_neg]
  rintro rfl
  simp at hm

/-- In a finite poset with `⊤` graded of rank `n`, the rank of `⊤` is `n`. -/
theorem posetRank_top_of_isGradedOfRank {α : Type*} [PartialOrder α] [Finite α] [OrderTop α]
    {n : ℕ} (hn : IsGradedOfRank α n) : posetRank (⊤ : α) = n := by
  have h := hn.height_add_coheight ⊤
  rw [Order.coheight_top, add_zero] at h
  rw [posetRank, h, ENat.toNat_natCast]

/-- The `ab`-index of a poset graded of rank `n` has no word of length other than `n - 1`. -/
theorem coeffW_posetABIndex_eq_zero {α : Type*} [PartialOrder α] [Fintype α] [BoundedOrder α]
    {n : ℕ} (hn : IsGradedOfRank α n) {m : List ABLetter} (hm : m.length ≠ n - 1) :
    coeffW (posetABIndex α) m = 0 := by
  rw [posetABIndex, coeffW_sum]
  refine sum_eq_zero fun S _ => ?_
  rw [coeffW_zsmul, coeffW_charMonomial_eq_zero S (by rwa [posetRank_top_of_isGradedOfRank hn]),
    mul_zero]

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

section OrderIso

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

variable [Fintype α] [Fintype β]

/-- Isomorphic finite posets have the same flag `f`-vector. -/
theorem flagF_eq_of_orderIso (e : α ≃o β) (S : Finset ℕ) : flagF α S = flagF β S := by
  unfold flagF
  refine numMaxChains_congr
    { toEquiv := e.toEquiv.subtypeEquiv fun x => ?_
      map_rel_iff' := fun {x y} => ?_ }
  · simp [rankSelected, posetRank_orderIso]
  · simp

/-- Isomorphic finite posets have the same flag `h`-vector. -/
theorem flagH_eq_of_orderIso (e : α ≃o β) (S : Finset ℕ) : flagH α S = flagH β S := by
  simp only [flagH, flagF_eq_of_orderIso e]

/-- Isomorphic finite posets with `0̂, 1̂` have the same `ab`-index. -/
theorem posetABIndex_eq_of_orderIso [BoundedOrder α] [BoundedOrder β] (e : α ≃o β) :
    posetABIndex α = posetABIndex β := by
  have h : posetRank (⊤ : β) = posetRank (⊤ : α) := by
    rw [← e.map_top, posetRank_orderIso]
  simp only [posetABIndex, h, flagH_eq_of_orderIso e]

end OrderIso

section Graded

variable {α : Type*} [PartialOrder α] [Finite α] {n : ℕ}

/-- In a finite graded poset, `ℓ(s,t) + ℓ(t,u) = ℓ(s,u)` for `s ≤ t ≤ u`. -/
theorem intervalLength_add_intervalLength (hn : IsGradedOfRank α n) {s t u : α} (hst : s ≤ t)
    (htu : t ≤ u) : intervalLength s t + intervalLength t u = intervalLength s u := by
  have hG := (isGradedOfRank_iff.1 hn).2.1
  rw [intervalLength_eq_posetRank_sub hG hst, intervalLength_eq_posetRank_sub hG htu,
    intervalLength_eq_posetRank_sub hG (hst.trans htu)]
  have h1 := hG.posetRank_strictMono.monotone hst
  have h2 := hG.posetRank_strictMono.monotone htu
  omega

/-- In a finite graded poset, `ℓ(s,u) ≥ 1` for `s < u`. -/
theorem one_le_intervalLength_of_lt (hn : IsGradedOfRank α n) {s u : α} (hsu : s < u) :
    1 ≤ intervalLength s u := by
  have hG := (isGradedOfRank_iff.1 hn).2.1
  rw [intervalLength_eq_posetRank_sub hG hsu.le]
  have := hG.posetRank_strictMono hsu
  omega

/-- In a finite graded poset, `ℓ(s,s) = 0`. -/
theorem intervalLength_self_of_isGradedOfRank (hn : IsGradedOfRank α n) (s : α) :
    intervalLength s s = 0 := by
  rw [intervalLength_eq_posetRank_sub (isGradedOfRank_iff.1 hn).2.1 le_rfl, Nat.sub_self]

end Graded

/-- `θ(c² - 2d) = (a - b)²` for the substitution `θ : c ↦ a + b, d ↦ ab + ba`. -/
theorem cdSubst_c_sq_sub_two_d :
    cdSubst (FreeAlgebra.ι ℤ CDLetter.c ^ 2 - 2 * FreeAlgebra.ι ℤ CDLetter.d) =
      (FreeAlgebra.ι ℤ ABLetter.a - FreeAlgebra.ι ℤ ABLetter.b) ^ 2 := by
  simp only [map_sub, map_mul, map_pow, map_ofNat, cdSubst, FreeAlgebra.lift_ι_apply]
  noncomm_ring

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-- The letter `a` of `ℤ⟨a,b⟩`. -/
local notation "𝐚" => FreeAlgebra.ι ℤ ABLetter.a

/-- The letter `b` of `ℤ⟨a,b⟩`. -/
local notation "𝐛" => FreeAlgebra.ι ℤ ABLetter.b

section Interval

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [DecidableLE α]

/-- The `ab`-index `Ψ_{[s,u]}` of the interval `[s,u]` (the subtype `Set.Icc s u`, with
`0̂ = s` and `1̂ = u`, via Mathlib's `BoundedOrder` instance under `Fact (s ≤ u)`) when
`s ≤ u`, and `0` otherwise. For `s = u` it is `1` (the convention `Ψ_{[t,t]} = 1`). -/
noncomputable def intervalABIndex (s u : α) : FreeAlgebra ℤ ABLetter :=
  if h : s ≤ u then
    haveI : Fact (s ≤ u) := ⟨h⟩
    posetABIndex (Set.Icc s u)
  else 0

end Interval

section ABIndex

variable (α : Type*) [PartialOrder α] [Fintype α] [BoundedOrder α]

/-- `Ψ_P(a + b, b) = ∑_{S ⊆ [n-1]} α_P(S) u_S` for a poset with `0̂, 1̂` of rank `n = ρ(1̂)`,
an immediate consequence of (3.52)/(3.53) (p. 359). No gradedness is needed. -/
@[enumerative_combinatorics "lem_3_17_p359_ab_index_alpha"]
theorem abShift_posetABIndex :
    abShift (posetABIndex α) =
      ∑ S ∈ (Icc 1 (posetRank (⊤ : α) - 1)).powerset,
        (flagF α S : ℤ) • charMonomial (posetRank (⊤ : α)) S := by
  set n := posetRank (⊤ : α)
  simp only [posetABIndex]
  rw [map_sum, sum_congr rfl fun S hS => by
    rw [map_zsmul, abShift_charMonomial n (mem_powerset.1 hS), smul_sum]]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  rw [← sum_powerset_flagH, sum_smul]
  simp_rw [smul_ite, smul_zero]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext S
  simp only [mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.trans (mem_powerset.1 hT), h⟩⟩

/-- The chain formula (3.80) (p. 360): for a graded poset `P` with `0̂, 1̂` of rank `n ≥ 1`,
`Ψ_P = ∑ (a - b)^{ρ(t₀,t₁) - 1} b (a - b)^{ρ(t₁,t₂) - 1} b ⋯ b (a - b)^{ρ(t_{k-1},t_k) - 1}`,
the sum over all chains `0̂ = t₀ < t₁ < ⋯ < t_k = 1̂` (here `1 ≤ k ≤ n`; each factor `b` sits
between two consecutive powers). The hypothesis `1 ≤ n` excludes the one-point poset, for which
the only chain has `k = 0` and the printed product is meaningless. Eulerian is not needed. -/
@[enumerative_combinatorics "lem_3_17_p360_chain_formula"]
theorem posetABIndex_eq_sum_chains [LocallyFiniteOrder α] {n : ℕ} (hn : IsGradedOfRank α n)
    (hn1 : 1 ≤ n) :
    open Classical in
    posetABIndex α =
      ∑ k ∈ Icc 1 n, ∑ f ∈ (univ : Finset (Fin (k + 1) → α)).filter
          (fun f => StrictMono f ∧ f 0 = ⊥ ∧ f (Fin.last k) = ⊤),
        (List.ofFn fun i : Fin k =>
          (𝐚 - 𝐛) ^ (intervalLength (f i.castSucc) (f i.succ) - 1) *
            (if (i : ℕ) + 1 < k then 𝐛 else 1)).prod := by
  obtain ⟨-, hG, hmax⟩ := isGradedOfRank_iff.1 hn
  have htop : posetRank (⊤ : α) = n := hmax ⊤ isMax_top
  have hbot : posetRank (⊥ : α) = 0 := posetRank_eq_zero_of_isMin isMin_bot
  have hbt : (⊥ : α) < ⊤ := lt_of_le_of_ne bot_le fun h => by
    rw [h] at hbot
    omega
  rw [← abShiftInv_abShift (posetABIndex α), abShift_posetABIndex, htop,
    sum_flagF_smul_charMonomial_eq_sum_chainsInIoo hn, map_sum]
  simp only [abShiftInv_charMonomial]
  have h : chainWordSum (𝐚 - 𝐛) 𝐛 (⊥ : α) ⊤ =
      ∑ c ∈ chainsInIoo (⊥ : α) ⊤, abWord n (c.image posetRank) (𝐚 - 𝐛) 𝐛 := by
    simp only [chainWordSum, hbot, htop, Nat.sub_zero]
  rw [← h, chainWordSum_eq_chainProdSum hn _ _ hbt]
  rfl

omit [Fintype α] [BoundedOrder α] in
variable {α} in
/-- In a graded poset, `Ψ_{[s,u]}` is the sum over the chains `c` of `(s,u)` of the words in
`a - b`, `b` with `b` exactly at the positions `ρ(y) - ρ(s)`, `y ∈ c`. -/
theorem intervalABIndex_eq_chainWordSum [LocallyFiniteOrder α] [DecidableLE α]
    (hP : IsGraded α) {s u : α} (hsu : s ≤ u) :
    intervalABIndex s u = chainWordSum (𝐚 - 𝐛) 𝐛 s u := by
  classical
  have : Fact (s ≤ u) := ⟨hsu⟩
  obtain ⟨hG, hrk⟩ := hP.isGradedOfRank_Icc_posetRank_sub hsu
  have htop : posetRank (⊤ : Set.Icc s u) = posetRank u - posetRank s := by
    rw [hrk]
    rfl
  rw [intervalABIndex, dif_pos hsu, ← abShiftInv_abShift (posetABIndex _),
    abShift_posetABIndex, htop, sum_flagF_smul_charMonomial_eq_sum_chainsInIoo hG,
    sum_chainsInIoo_Icc hP (charMonomial (posetRank u - posetRank s)), map_sum]
  simp only [chainWordSum, abShiftInv_charMonomial]

omit [Fintype α] in
/-- (3.81) (p. 360): in a graded poset `P` with `0̂, 1̂`, for `s < u`,
`Ψ_{[s,u]} = (a - b)^{ρ(s,u) - 1} + ∑_{t ∈ (s,u)} Ψ_{[s,t]} b (a - b)^{ρ(t,u) - 1}`.
(Both exponents are `≥ 0` since `s < u` and `t < u`.) -/
@[enumerative_combinatorics "lem_3_17_p360_psi_rec"]
theorem intervalABIndex_eq_sum_Ioo [LocallyFiniteOrder α] [DecidableLE α] {n : ℕ}
    (hn : IsGradedOfRank α n)
    {s u : α} (hsu : s < u) :
    intervalABIndex s u =
      (𝐚 - 𝐛) ^ (intervalLength s u - 1) +
        ∑ t ∈ Ioo s u, intervalABIndex s t * 𝐛 * (𝐚 - 𝐛) ^ (intervalLength t u - 1) := by
  have : Fintype α := ⟨Finset.Icc ⊥ ⊤, fun _ => mem_Icc.2 ⟨bot_le, le_top⟩⟩
  have hG : IsGraded α := (isGradedOfRank_iff.1 hn).2.1
  rw [intervalABIndex_eq_chainWordSum hG hsu.le, chainWordSum_eq hG _ _ s u,
    intervalLength_eq_posetRank_sub hG hsu.le]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have ht' := mem_Ioo.1 ht
  rw [intervalABIndex_eq_chainWordSum hG ht'.1.le, intervalLength_eq_posetRank_sub hG ht'.2.le]

omit [Fintype α] in
/-- (3.82) (p. 361): in a graded poset `P` with `0̂, 1̂`, for `s < u`,
`Ψ_{[s,u]} a = (a - b)^{ρ(s,u)} + ∑_{t ∈ (s,u]} Ψ_{[s,t]} b (a - b)^{ρ(t,u)}`
(obtained from (3.81) by multiplying on the right by `a - b` and adding `Ψ_{[s,u]} b`). -/
@[enumerative_combinatorics "lem_3_17_p361_psi_rec_a"]
theorem intervalABIndex_mul_a [LocallyFiniteOrder α] [DecidableLE α] {n : ℕ}
    (hn : IsGradedOfRank α n)
    {s u : α} (hsu : s < u) :
    intervalABIndex s u * 𝐚 =
      (𝐚 - 𝐛) ^ intervalLength s u +
        ∑ t ∈ Ioc s u, intervalABIndex s t * 𝐛 * (𝐚 - 𝐛) ^ intervalLength t u := by
  classical
  have : Fintype α := ⟨Finset.Icc ⊥ ⊤, fun _ => mem_Icc.2 ⟨bot_le, le_top⟩⟩
  have hG : IsGraded α := (isGradedOfRank_iff.1 hn).2.1
  have hmono := hG.posetRank_strictMono
  have hpos : ∀ {t : α}, t < u → intervalLength t u ≠ 0 := fun {t} htu => by
    rw [intervalLength_eq_posetRank_sub hG htu.le]
    have := hmono htu
    omega
  have huu : intervalLength u u = 0 := by
    rw [intervalLength_eq_posetRank_sub hG le_rfl, Nat.sub_self]
  rw [← Finset.Ioo_insert_right hsu, sum_insert (by simp), huu, pow_zero, mul_one]
  conv_lhs => rw [show 𝐚 = (𝐚 - 𝐛) + 𝐛 from (sub_add_cancel _ _).symm, mul_add]
  nth_rewrite 1 [intervalABIndex_eq_sum_Ioo α hn hsu]
  rw [add_mul, sum_mul, pow_sub_one_mul (hpos hsu)]
  have hsum : ∑ t ∈ Ioo s u,
      intervalABIndex s t * 𝐛 * (𝐚 - 𝐛) ^ (intervalLength t u - 1) * (𝐚 - 𝐛) =
      ∑ t ∈ Ioo s u, intervalABIndex s t * 𝐛 * (𝐚 - 𝐛) ^ intervalLength t u :=
    sum_congr rfl fun t ht => by
      rw [mul_assoc, pow_sub_one_mul (hpos (mem_Ioo.1 ht).2)]
  rw [hsum]
  abel

/-- In an Eulerian poset, `∑_{t ∈ [v,w]} (-1)^{ℓ(t,w)} = δ(v,w)`. -/
theorem sum_Icc_neg_one_pow_intervalLength [LocallyFiniteOrder α] [DecidableEq α] {R : Type*}
    [Ring R] (hP : IsEulerian α) (v w : α) :
    ∑ t ∈ Icc v w, ((-1) ^ intervalLength t w : R) = if v = w then 1 else 0 := by
  have h := IncidenceAlgebra.sum_Icc_mu_left (𝕜 := ℤ) v w
  rw [Finset.sum_congr rfl fun t ht => hP.2 t w (Finset.mem_Icc.1 ht).2] at h
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  rw [h']

/-- Inversion in an Eulerian poset: if `F(w) = ∑_{t ∈ [s,w]} G(t) x^{ℓ(t,w)}` for all `w ≥ s`,
then `G(w) = ∑_{t ∈ [s,w]} (-1)^{ℓ(t,w)} F(t) x^{ℓ(t,w)}`. -/
theorem eq_sum_Icc_neg_one_pow_of_eq_sum_Icc [LocallyFiniteOrder α] [DecidableEq α] {R : Type*}
    [Ring R] (hP : IsEulerian α) (x : R) {s : α} {F G : α → R}
    (hFG : ∀ w, s ≤ w → F w = ∑ t ∈ Icc s w, G t * x ^ intervalLength t w) {w : α}
    (hsw : s ≤ w) :
    G w = ∑ t ∈ Icc s w, (-1) ^ intervalLength t w * F t * x ^ intervalLength t w := by
  obtain ⟨n, hn⟩ := hP.1
  have hcomm : ∀ (k : ℕ) (y : R), (-1) ^ k * y = y * (-1) ^ k :=
    fun k y => ((Commute.neg_one_left y).pow_left k).eq
  calc G w = ∑ v ∈ Icc s w, G v * x ^ intervalLength v w * (if v = w then 1 else 0) := by
          rw [Finset.sum_eq_single_of_mem w (Finset.mem_Icc.2 ⟨hsw, le_rfl⟩)]
          · simp [intervalLength_self_of_isGradedOfRank hn]
          · intro v _ hv
            simp [hv]
    _ = ∑ v ∈ Icc s w, ∑ t ∈ Icc v w,
          G v * x ^ intervalLength v w * (-1) ^ intervalLength t w := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [← Finset.mul_sum, sum_Icc_neg_one_pow_intervalLength α hP v w]
    _ = ∑ t ∈ Icc s w, ∑ v ∈ Icc s t,
          G v * x ^ intervalLength v w * (-1) ^ intervalLength t w := by
          refine Finset.sum_comm' fun v t => ?_
          simp only [Finset.mem_Icc]
          exact ⟨fun ⟨⟨h1, _⟩, h3, h4⟩ => ⟨⟨h1, h3⟩, h1.trans h3, h4⟩,
            fun ⟨⟨h1, h2⟩, _, h4⟩ => ⟨⟨h1, h2.trans h4⟩, h2, h4⟩⟩
    _ = ∑ t ∈ Icc s w, (-1) ^ intervalLength t w * F t * x ^ intervalLength t w := by
          refine Finset.sum_congr rfl fun t ht => ?_
          obtain ⟨hst, htw⟩ := Finset.mem_Icc.1 ht
          rw [hFG t hst, mul_assoc, hcomm, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v hv => ?_
          obtain ⟨_, hvt⟩ := Finset.mem_Icc.1 hv
          rw [← intervalLength_add_intervalLength hn hvt htw, pow_add]
          simp only [mul_assoc]

/-- (3.83) (p. 361): in an Eulerian poset `P`, for `s < u`,
`Ψ_{[s,u]} = -(-1)^{ρ(s,u)} (a - b)^{ρ(s,u) - 1}
  - ∑_{t ∈ (s,u)} Ψ_{[s,t]} a (-1)^{ρ(t,u)} (a - b)^{ρ(t,u) - 1}`. -/
@[enumerative_combinatorics "lem_3_17_p361_psi_rec_dual"]
theorem intervalABIndex_eq_neg_sum_Ioo [LocallyFiniteOrder α] [DecidableEq α] [DecidableLE α]
    (hP : IsEulerian α)
    {s u : α} (hsu : s < u) :
    intervalABIndex s u =
      -((-1) ^ intervalLength s u * (𝐚 - 𝐛) ^ (intervalLength s u - 1)) -
        ∑ t ∈ Ioo s u, intervalABIndex s t * 𝐚 *
          ((-1) ^ intervalLength t u * (𝐚 - 𝐛) ^ (intervalLength t u - 1)) := by
  obtain ⟨n, hn⟩ := hP.1
  set x : FreeAlgebra ℤ ABLetter := 𝐚 - 𝐛 with hx_def
  let F : α → FreeAlgebra ℤ ABLetter := fun t => if t = s then 1 else intervalABIndex s t * 𝐚
  let G : α → FreeAlgebra ℤ ABLetter := fun t => if t = s then 1 else intervalABIndex s t * 𝐛
  have step1 : ∀ w, s ≤ w → F w = ∑ t ∈ Icc s w, G t * x ^ intervalLength t w := by
    intro w hsw
    rcases hsw.eq_or_lt with rfl | hsw
    · simp [F, G, intervalLength_self_of_isGradedOfRank hn]
    · rw [← Finset.Ioc_insert_left hsw.le, Finset.sum_insert (by simp)]
      simp only [F, G, if_pos rfl, one_mul, if_neg hsw.ne']
      rw [intervalABIndex_mul_a α hn hsw]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [if_neg (Finset.mem_Ioc.1 ht).1.ne']
  have hsu' := eq_sum_Icc_neg_one_pow_of_eq_sum_Icc α hP x step1 hsu.le
  rw [← Finset.Ioc_insert_left hsu.le, Finset.sum_insert (by simp),
    ← Finset.Ioo_insert_right hsu, Finset.sum_insert (by simp)] at hsu'
  simp only [G, F, if_pos rfl, if_neg hsu.ne', intervalLength_self_of_isGradedOfRank hn,
    pow_zero, one_mul, mul_one] at hsu'
  rw [Finset.sum_congr rfl fun t ht => by rw [if_neg (Finset.mem_Ioo.1 ht).1.ne']] at hsu'
  have hx0 : x ≠ 0 := by
    rw [hx_def, sub_ne_zero]
    exact fun h => by cases FreeAlgebra.ι_injective (R := ℤ) h
  refine mul_right_cancel₀ hx0 ?_
  have hL : intervalABIndex s u * x = intervalABIndex s u * 𝐚 - intervalABIndex s u * 𝐛 := by
    rw [hx_def, mul_sub]
  have hR : (-((-1) ^ intervalLength s u * x ^ (intervalLength s u - 1)) -
        ∑ t ∈ Ioo s u, intervalABIndex s t * 𝐚 *
          ((-1) ^ intervalLength t u * x ^ (intervalLength t u - 1))) * x =
      -((-1) ^ intervalLength s u * x ^ intervalLength s u) -
        ∑ t ∈ Ioo s u, (-1) ^ intervalLength t u * (intervalABIndex s t * 𝐚) *
          x ^ intervalLength t u := by
    rw [sub_mul, neg_mul, mul_assoc,
      pow_sub_one_mul (Nat.one_le_iff_ne_zero.mp (one_le_intervalLength_of_lt hn hsu)),
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [mul_assoc (intervalABIndex s t * 𝐚), mul_assoc ((-1) ^ intervalLength t u),
      pow_sub_one_mul (Nat.one_le_iff_ne_zero.mp
        (one_le_intervalLength_of_lt hn (Finset.mem_Ioo.1 ht).2)), ← mul_assoc,
      ← ((Commute.neg_one_left (intervalABIndex s t * 𝐚)).pow_left _).eq]
  rw [hL, hR, hsu']
  abel

/-- `(a - b)^{r - 1} - (-1)^r (a - b)^{r - 1}` is a `cd`-polynomial. -/
theorem exists_cdSubst_eq_sub_neg_one_pow_mul (r : ℕ) :
    ∃ ε : FreeAlgebra ℤ CDLetter,
      cdSubst ε = (𝐚 - 𝐛) ^ (r - 1) - (-1) ^ r * (𝐚 - 𝐛) ^ (r - 1) := by
  rcases Nat.even_or_odd r with hr | ⟨i, rfl⟩
  · exact ⟨0, by simp [hr.neg_one_pow]⟩
  · refine ⟨2 * (FreeAlgebra.ι ℤ CDLetter.c ^ 2 - 2 * FreeAlgebra.ι ℤ CDLetter.d) ^ i, ?_⟩
    rw [Odd.neg_one_pow ⟨i, rfl⟩, map_mul, map_pow, cdSubst_c_sq_sub_two_d, ← pow_mul,
      Nat.add_sub_cancel, map_ofNat, neg_one_mul, sub_neg_eq_add, two_mul]

/-- For `j ≥ 1`, `b (a - b)^{j - 1} - a (-1)^j (a - b)^{j - 1}` is a `cd`-polynomial. -/
theorem exists_cdSubst_eq_b_mul_sub_a_mul {j : ℕ} (hj : 1 ≤ j) :
    ∃ ζ : FreeAlgebra ℤ CDLetter,
      cdSubst ζ = 𝐛 * (𝐚 - 𝐛) ^ (j - 1) - 𝐚 * ((-1) ^ j * (𝐚 - 𝐛) ^ (j - 1)) := by
  have hc : cdSubst (FreeAlgebra.ι ℤ CDLetter.c) = 𝐚 + 𝐛 := by
    simp [cdSubst, FreeAlgebra.lift_ι_apply]
  rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · refine ⟨-(FreeAlgebra.ι ℤ CDLetter.c ^ 2 - 2 * FreeAlgebra.ι ℤ CDLetter.d) ^ i, ?_⟩
    rw [Even.neg_one_pow ⟨i, rfl⟩, map_neg, map_pow, cdSubst_c_sq_sub_two_d, ← pow_mul, one_mul,
      ← two_mul, show 2 * i = 2 * i - 1 + 1 by omega, pow_succ', Nat.add_sub_cancel, sub_mul]
    abel
  · refine ⟨FreeAlgebra.ι ℤ CDLetter.c *
      (FreeAlgebra.ι ℤ CDLetter.c ^ 2 - 2 * FreeAlgebra.ι ℤ CDLetter.d) ^ i, ?_⟩
    rw [Odd.neg_one_pow ⟨i, rfl⟩, map_mul, map_pow, cdSubst_c_sq_sub_two_d, hc, ← pow_mul,
      Nat.add_sub_cancel, neg_one_mul, mul_neg, sub_neg_eq_add, add_mul, add_comm]

/-- In an Eulerian poset, every interval `[s,u]` with `s < u` has a `cd`-index. -/
theorem exists_cdSubst_eq_intervalABIndex [LocallyFiniteOrder α] [DecidableEq α] [DecidableLE α]
    (hP : IsEulerian α) {s u : α} (hsu : s < u) :
    ∃ Φ : FreeAlgebra ℤ CDLetter, cdSubst Φ = intervalABIndex s u := by
  obtain ⟨n, hn⟩ := hP.1
  suffices h : ∀ r : ℕ, ∀ s u : α, s < u → intervalLength s u = r →
      ∃ Φ : FreeAlgebra ℤ CDLetter, cdSubst Φ = intervalABIndex s u from h _ s u hsu rfl
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro s u hsu hr
  have : ∀ t ∈ Ioo s u, ∃ Φ : FreeAlgebra ℤ CDLetter, cdSubst Φ = intervalABIndex s t := by
    intro t ht
    obtain ⟨hst, htu⟩ := Finset.mem_Ioo.1 ht
    have hlt : intervalLength s t < r := by
      rw [← hr, ← intervalLength_add_intervalLength hn hst.le htu.le]
      have := one_le_intervalLength_of_lt hn htu
      omega
    exact ih _ hlt s t hst rfl
  choose! Φt hΦt using this
  have : ∀ t ∈ Ioo s u, ∃ ζ : FreeAlgebra ℤ CDLetter,
      cdSubst ζ = 𝐛 * (𝐚 - 𝐛) ^ (intervalLength t u - 1) -
        𝐚 * ((-1) ^ intervalLength t u * (𝐚 - 𝐛) ^ (intervalLength t u - 1)) := fun t ht =>
    exists_cdSubst_eq_b_mul_sub_a_mul (one_le_intervalLength_of_lt hn (Finset.mem_Ioo.1 ht).2)
  choose! ζ hζt using this
  obtain ⟨ε, hε'⟩ := exists_cdSubst_eq_sub_neg_one_pow_mul r
  subst hr
  refine exists_cdSubst_eq_of_cdSubst_eq_smul (k := 2) two_ne_zero
    (P := ε + ∑ t ∈ Ioo s u, Φt t * ζ t) ?_
  rw [two_smul]
  nth_rewrite 1 [intervalABIndex_eq_sum_Ioo α hn hsu]
  rw [intervalABIndex_eq_neg_sum_Ioo α hP hsu, map_add, map_sum, hε',
    Finset.sum_congr rfl fun t ht => by rw [map_mul, hΦt t ht, hζt t ht]]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]
  abel

/-- Theorem 3.17.1 (p. 359): if `P` is an Eulerian poset, there is a polynomial `Φ_P(c,d)` in
the noncommuting variables `c, d` (with integer coefficients) such that
`Ψ_P(a,b) = Φ_P(a + b, ab + ba)`. -/
@[enumerative_combinatorics "thm_3_17_1"]
theorem exists_cdSubst_eq_posetABIndex [LocallyFiniteOrder α] [DecidableEq α] (hP : IsEulerian α) :
    ∃ Φ : FreeAlgebra ℤ CDLetter, cdSubst Φ = posetABIndex α := by
  classical
  by_cases h0 : posetRank (⊤ : α) = 0
  · refine ⟨flagH α ∅ • 1, ?_⟩
    rw [posetABIndex, h0]
    simp [charMonomial]
  · have hbt : (⊥ : α) < ⊤ := by
      refine lt_of_le_of_ne bot_le fun h => h0 ?_
      rw [← h]
      exact posetRank_eq_zero_of_isMin isMin_bot
    obtain ⟨Φ, hΦ⟩ := exists_cdSubst_eq_intervalABIndex α hP hbt
    refine ⟨Φ, ?_⟩
    rw [hΦ, intervalABIndex, dif_pos bot_le]
    have : Fact ((⊥ : α) ≤ ⊤) := ⟨bot_le⟩
    exact posetABIndex_eq_of_orderIso
      { toFun := Subtype.val
        invFun := fun a => ⟨a, bot_le, le_top⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }

/-- The `cd`-index `Φ_P` of an Eulerian poset is unique (p. 360, "the `cd`-index"), since the
substitution `c ↦ a + b`, `d ↦ ab + ba` is injective (`cdSubst_injective`). -/
@[enumerative_combinatorics "lem_3_17_p361_cd_unique"]
theorem existsUnique_cdSubst_eq_posetABIndex [LocallyFiniteOrder α] [DecidableEq α]
    (hP : IsEulerian α) :
    ∃! Φ : FreeAlgebra ℤ CDLetter, cdSubst Φ = posetABIndex α := by
  obtain ⟨Φ, hΦ⟩ := exists_cdSubst_eq_posetABIndex α hP
  exact ⟨Φ, hΦ, fun Φ' h => cdSubst_injective (h.trans hΦ.symm)⟩

/-- (p. 361) If `P` is Eulerian of rank `n`, its `cd`-index `Φ_P` is homogeneous of degree
`n - 1` (`deg c = 1`, `deg d = 2`): an integer combination of the `cd`-words of weight `n - 1`.
(For `n = 0`, `Φ_P = 1` is the empty word, of weight `0`.) -/
@[enumerative_combinatorics "lem_3_17_p361_homogeneous"]
theorem exists_eq_sum_cdWordsOfWeight [LocallyFiniteOrder α] [DecidableEq α]
    (hP : IsEulerian α) {n : ℕ}
    (hn : IsGradedOfRank α n) (Φ : FreeAlgebra ℤ CDLetter) (hΦ : cdSubst Φ = posetABIndex α) :
    ∃ e : List CDLetter → ℤ, Φ = ∑ w ∈ cdWordsOfWeight (n - 1), e w • cdMonomial w := by
  -- only the gradedness `hn` is needed, not the Eulerian property
  obtain ⟨-, -⟩ := hP
  exact ⟨coeffW Φ, eq_sum_cdWordsOfWeight_of_coeffW_cdSubst fun m hm => by
    rw [hΦ]
    exact coeffW_posetABIndex_eq_zero hn hm⟩

end ABIndex

/-- The image of `cdSubst` is saturated in `ℤ⟨a,b⟩`: if `k ≠ 0` and `k Ψ` is a `cd`-polynomial,
then so is `Ψ`. Not in the book; it replaces the division by `2` at the end of the proof of
Theorem 3.17.1, which the book performs over `ℚ⟨a,b⟩`. -/
@[enumerative_combinatorics "lem_3_17_p361_cd_saturated"]
theorem exists_cdSubst_eq_of_smul {k : ℤ} (hk : k ≠ 0) {Ψ : FreeAlgebra ℤ ABLetter}
    {Φ : FreeAlgebra ℤ CDLetter} (h : cdSubst Φ = k • Ψ) :
    ∃ Φ' : FreeAlgebra ℤ CDLetter, cdSubst Φ' = Ψ :=
  exists_cdSubst_eq_of_cdSubst_eq_smul hk h

/-- (p. 361, Exercise 1.35(c)) The number of `cd`-words of weight `k` (compositions of `k` into
parts `1` and `2`) is the Fibonacci number `F_{k+1}` (`F_1 = F_2 = 1`); with `k = n - 1`, the
number of `cd`-monomials of degree `n - 1` is `F_n`. -/
@[enumerative_combinatorics "lem_3_17_p361_card_cd_words"]
theorem card_cdWordsOfWeight (k : ℕ) : #(cdWordsOfWeight k) = Nat.fib (k + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [cdWordsOfWeight]
    | 1, _ => simp [cdWordsOfWeight]
    | k + 2, ih =>
      have hdisj : Disjoint ((cdWordsOfWeight (k + 1)).image (List.cons .c))
          ((cdWordsOfWeight k).image (List.cons .d)) := by
        refine disjoint_left.2 fun w h1 h2 => ?_
        obtain ⟨u, -, rfl⟩ := mem_image.1 h1
        obtain ⟨v, -, h⟩ := mem_image.1 h2
        simp at h
      rw [cdWordsOfWeight, card_union_of_disjoint hdisj,
        card_image_of_injective _ List.cons_injective,
        card_image_of_injective _ List.cons_injective, ih (k + 1) (by omega), ih k (by omega),
        Nat.fib_add_two (n := k + 1), add_comm]

end EnumerativeCombinatorics
