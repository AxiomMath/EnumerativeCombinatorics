/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Tactic.NoncommRing
public import EnumerativeCombinatorics.Permutation.DescentSet
public import EnumerativeCombinatorics.Permutation.CDIndex.MEquivalence

/-!
# The `cd`-index of `S_n` and the numbers `β_n(S)`

Section 1.6.3 of Stanley, *Enumerative Combinatorics* Vol. 1 (pp. 60-61): the substitution
`c = a + b`, `d = ab + ba` is injective, so Theorem 1.6.3 holds (`Ψ_n` is a unique polynomial
`Φ_n` in `c` and `d`, a sum of `E_n` monomials); and its application to the numbers `β_n(S)`:
the `d`-positions of a permutation, Proposition 1.6.4 and Corollary 1.6.5.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable {n : ℕ}

section CDIndex

open FreeAlgebra

variable {R X : Type*} [CommSemiring R]

/-- The coefficient of the word `m` in a noncommutative polynomial `P`. -/
noncomputable def coeffW (P : FreeAlgebra R X) (m : List X) : R :=
  (equivMonoidAlgebraFreeMonoid P).coeff (FreeMonoid.ofList m)

/-- The coefficient of a word in a sum is the sum of the coefficients. -/
theorem coeffW_add (P Q : FreeAlgebra R X) (m : List X) :
    coeffW (P + Q) m = coeffW P m + coeffW Q m := by
  simp [coeffW, MonoidAlgebra.coeff_add]

/-- Two noncommutative polynomials with the same coefficient on every word are equal. -/
theorem eq_of_coeffW {P Q : FreeAlgebra R X} (h : ∀ m, coeffW P m = coeffW Q m) : P = Q := by
  apply (equivMonoidAlgebraFreeMonoid (R := R) (X := X)).injective
  apply MonoidAlgebra.ext
  ext m
  simpa [coeffW] using h (FreeMonoid.toList m)

/-- The constant term of the scalar `r` is `r`. -/
theorem coeffW_algebraMap_nil (r : R) : coeffW (algebraMap R (FreeAlgebra R X) r) [] = r := by
  simp [coeffW, equivMonoidAlgebraFreeMonoid, MonoidAlgebra.coeff_single]

/-- A scalar has coefficient `0` on every nonempty word. -/
theorem coeffW_algebraMap_cons (r : R) (y : X) (m : List X) :
    coeffW (algebraMap R (FreeAlgebra R X) r) (y :: m) = 0 := by
  simp [coeffW, equivMonoidAlgebraFreeMonoid, MonoidAlgebra.coeff_single, FreeMonoid.ofList_cons]

/-- Every coefficient of `0` is `0`. -/
@[simp]
theorem coeffW_zero (m : List X) : coeffW (0 : FreeAlgebra R X) m = 0 := by
  simp [coeffW]

/-- The constant term of the integer `r` is `r`. -/
theorem coeffW_intCast_nil (r : ℤ) : coeffW (r : FreeAlgebra ℤ X) [] = r := by
  rw [← eq_intCast (algebraMap ℤ (FreeAlgebra ℤ X)) r, coeffW_algebraMap_nil]

/-- An integer has coefficient `0` on every nonempty word. -/
theorem coeffW_intCast_cons (r : ℤ) (y : X) (m : List X) :
    coeffW (r : FreeAlgebra ℤ X) (y :: m) = 0 := by
  rw [← eq_intCast (algebraMap ℤ (FreeAlgebra ℤ X)) r, coeffW_algebraMap_cons]

/-- The generator `ι R x` corresponds to the monomial of the one-letter word `x`. -/
theorem equivMonoidAlgebraFreeMonoid_ι (x : X) :
    equivMonoidAlgebraFreeMonoid (ι R x) = MonoidAlgebra.single (FreeMonoid.of x) (1 : R) := by
  simp [equivMonoidAlgebraFreeMonoid]

/-- The product `x P` has constant term `0`. -/
theorem coeffW_ι_mul_nil (x : X) (P : FreeAlgebra R X) : coeffW (ι R x * P) [] = 0 := by
  rw [coeffW, map_mul, equivMonoidAlgebraFreeMonoid_ι]
  apply MonoidAlgebra.coeff_single_mul_of_forall_mul_ne
  intro d hd
  have := congrArg FreeMonoid.length hd
  simp only [FreeMonoid.length_mul, FreeMonoid.length_of, FreeMonoid.ofList_nil,
    FreeMonoid.length_one] at this
  omega

/-- The coefficient of `x P` on `y :: m` is that of `P` on `m` if `x = y`, and `0` otherwise. -/
theorem coeffW_ι_mul_cons [DecidableEq X] (x : X) (P : FreeAlgebra R X) (y : X) (m : List X) :
    coeffW (ι R x * P) (y :: m) = if x = y then coeffW P m else 0 := by
  rw [coeffW, map_mul, equivMonoidAlgebraFreeMonoid_ι]
  split_ifs with hxy
  · subst hxy
    rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff (FreeMonoid.ofList m), one_mul]
    · rfl
    · intro m' _
      rw [FreeMonoid.ofList_cons]
      exact ⟨mul_left_cancel, fun h => h ▸ rfl⟩
  · apply MonoidAlgebra.coeff_single_mul_of_forall_mul_ne
    intro d hd
    have := congrArg FreeMonoid.toList hd
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_ofList,
      List.singleton_append, List.cons.injEq] at this
    exact hxy this.1

/-- The left derivative `∂ₓ P`: its coefficient on `m` is that of `P` on `x :: m`. -/
noncomputable def lDeriv (x : X) (P : FreeAlgebra R X) : FreeAlgebra R X :=
  equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.ofCoeff
    (Finsupp.comapDomain (fun m => FreeMonoid.of x * m) (equivMonoidAlgebraFreeMonoid P).coeff
      (fun _ _ _ _ h => mul_left_cancel h)))

/-- The coefficient of `∂ₓ P` on `m` is that of `P` on `x :: m`. -/
theorem coeffW_lDeriv (x : X) (P : FreeAlgebra R X) (m : List X) :
    coeffW (lDeriv x P) m = coeffW P (x :: m) := by
  simp only [coeffW, lDeriv, AlgEquiv.apply_symm_apply, FreeMonoid.ofList_cons]
  exact Finsupp.comapDomain_apply _ _ _ _

/-- A polynomial in `c`, `d` is its constant term plus `c ∂_c P + d ∂_d P`. -/
theorem eq_algebraMap_add_lDeriv (P : FreeAlgebra ℤ CDLetter) :
    P = algebraMap ℤ _ (coeffW P []) + ι ℤ CDLetter.c * lDeriv CDLetter.c P +
      ι ℤ CDLetter.d * lDeriv CDLetter.d P := by
  apply eq_of_coeffW
  rintro (_ | ⟨y, m⟩)
  · simp [coeffW_add, coeffW_ι_mul_nil, coeffW_intCast_nil]
  · cases y <;> simp [coeffW_add, coeffW_ι_mul_cons, coeffW_intCast_cons, coeffW_lDeriv]

/-- `θ(P) = P₀ + a (θ ∂_c P + b θ ∂_d P) + b (θ ∂_c P + a θ ∂_d P)`. -/
theorem cdSubst_eq_decomp (P : FreeAlgebra ℤ CDLetter) :
    cdSubst P = algebraMap ℤ _ (coeffW P []) +
      ι ℤ ABLetter.a * (cdSubst (lDeriv .c P) + ι ℤ ABLetter.b * cdSubst (lDeriv .d P)) +
      ι ℤ ABLetter.b * (cdSubst (lDeriv .c P) + ι ℤ ABLetter.a * cdSubst (lDeriv .d P)) := by
  conv_lhs => rw [eq_algebraMap_add_lDeriv P]
  simp only [map_add, map_mul, AlgHom.commutes, cdSubst, FreeAlgebra.lift_ι_apply]
  noncomm_ring

/-- The substitution `θ` preserves the constant term. -/
theorem coeffW_cdSubst_nil (P : FreeAlgebra ℤ CDLetter) :
    coeffW (cdSubst P) [] = coeffW P [] := by
  rw [cdSubst_eq_decomp]
  simp [coeffW_add, coeffW_ι_mul_nil, coeffW_intCast_nil]

/-- If `θ(P) = 0` then `θ(∂_c P) = 0` and `θ(∂_d P) = 0`. -/
theorem cdSubst_lDeriv_eq_zero {P : FreeAlgebra ℤ CDLetter} (h : cdSubst P = 0) :
    cdSubst (lDeriv .c P) = 0 ∧ cdSubst (lDeriv .d P) = 0 := by
  set Qc := cdSubst (lDeriv .c P)
  set Qd := cdSubst (lDeriv .d P)
  have h0 := cdSubst_eq_decomp P
  rw [h] at h0
  have ha : Qc + ι ℤ ABLetter.b * Qd = 0 := by
    apply eq_of_coeffW
    intro m
    have := congrArg (coeffW · (ABLetter.a :: m)) h0
    simpa [coeffW_add, coeffW_ι_mul_cons, coeffW_intCast_cons, eq_comm] using this
  have hb : Qc + ι ℤ ABLetter.a * Qd = 0 := by
    apply eq_of_coeffW
    intro m
    have := congrArg (coeffW · (ABLetter.b :: m)) h0
    simpa [coeffW_add, coeffW_ι_mul_cons, coeffW_intCast_cons, eq_comm] using this
  have hd : Qd = 0 := by
    apply eq_of_coeffW
    intro m
    have h1 : ι ℤ ABLetter.b * Qd = ι ℤ ABLetter.a * Qd := by
      rw [eq_neg_of_add_eq_zero_right ha, eq_neg_of_add_eq_zero_right hb]
    have := congrArg (coeffW · (ABLetter.b :: m)) h1
    simpa [coeffW_ι_mul_cons] using this
  refine ⟨?_, hd⟩
  simpa [hd] using ha

/-- The substitution `c ↦ a + b`, `d ↦ ab + ba` is injective. -/
theorem cdSubst_injective : Function.Injective cdSubst := by
  have key : ∀ m (P : FreeAlgebra ℤ CDLetter), cdSubst P = 0 → coeffW P m = 0 := by
    intro m
    induction m with
    | nil => intro P h; rw [← coeffW_cdSubst_nil, h, coeffW_zero]
    | cons x m ih =>
      intro P h
      rw [← coeffW_lDeriv]
      cases x
      · exact ih _ (cdSubst_lDeriv_eq_zero h).1
      · exact ih _ (cdSubst_lDeriv_eq_zero h).2
  intro P Q h
  have h' : cdSubst (P - Q) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp (eq_of_coeffW fun m => (key m _ h').trans (coeffW_zero m).symm)

end CDIndex

/-- The sum of the `cd`-words of the alternating permutations is a `cd`-index:
`θ(∑_{w ∈ 𝒜_n} Φ_w) = Ψ_n`, since the classes of the alternating permutations partition `S_n`. -/
theorem cdSubst_sum_cdWord (n : ℕ) :
    cdSubst (∑ w ∈ univ.filter fun w : Equiv.Perm (Fin n) => IsAlternating ⇑w, cdWord w) =
      abIndex n := by
  rw [map_sum]
  simp_rw [cdSubst_cdWord]
  rw [abIndex, Finset.sum_comm' (t' := univ)
    (s' := fun v => univ.filter fun w : Equiv.Perm (Fin n) => IsAlternating ⇑w ∧ v ∈ mClass w)
    (fun _ _ => by simp)]
  refine sum_congr rfl fun v _ => ?_
  obtain ⟨w₀, ⟨hw₀, halt₀⟩, huniq⟩ := existsUnique_isAlternating_mem_mClass v
  have : (univ.filter fun w : Equiv.Perm (Fin n) => IsAlternating ⇑w ∧ v ∈ mClass w) = {w₀} := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun ⟨halt, hv⟩ => huniq w ⟨mem_mClass_comm hv, halt⟩, ?_⟩
    rintro rfl
    exact ⟨halt₀, mem_mClass_comm hw₀⟩
  rw [this, sum_singleton]

/-- Theorem 1.6.3, first part: the `ab`-index is `Φ_n(a + b, ab + ba)` for exactly one
noncommutative polynomial `Φ_n` in `c` and `d`, the `cd`-index. -/
@[enumerative_combinatorics "thm_1_6_3a"]
theorem existsUnique_cdSubst_eq_abIndex (n : ℕ) : ∃! Φ, cdSubst Φ = abIndex n :=
  ⟨_, cdSubst_sum_cdWord n, fun _ hΦ =>
    cdSubst_injective (hΦ.trans (cdSubst_sum_cdWord n).symm)⟩

/-- Theorem 1.6.3, second part: the `cd`-index is a sum of `E_n` monomials in `c` and `d`. -/
@[enumerative_combinatorics "thm_1_6_3b"]
theorem exists_cdIndex_eq_sum_monomials (n : ℕ) {Φ : FreeAlgebra ℤ CDLetter}
    (hΦ : cdSubst Φ = abIndex n) :
    ∃ ms : Multiset (List CDLetter), Multiset.card ms = eulerNumber n ∧
      Φ = (ms.map fun m => (m.map (FreeAlgebra.ι ℤ)).prod).sum := by
  set A := univ.filter fun w : Equiv.Perm (Fin n) => IsAlternating ⇑w
  refine ⟨A.val.map fun w => patternCDWord (minMaxPatterns w),
    by simp only [Multiset.card_map]; rfl, ?_⟩
  rw [cdSubst_injective (hΦ.trans (cdSubst_sum_cdWord n).symm), Multiset.map_map,
    Finset.sum_eq_multiset_sum]
  exact congrArg _ (Multiset.map_congr rfl fun w _ => cdWord_eq_prod_patternCDWord w)

/-- If `ω(S) = [n - 2]`, then `S` is the set of odd or of even elements of `[n - 1]`. -/
theorem eq_filter_odd_or_even_of_omega_eq_Icc {S : Finset ℕ} (hS : S ⊆ Icc 1 (n - 1))
    (h : omega n S = Icc 1 (n - 2)) :
    S = (Icc 1 (n - 1)).filter Odd ∨ S = (Icc 1 (n - 1)).filter Even := by
  have hstep : ∀ q, 1 ≤ q → q + 1 ≤ n - 1 → (q ∈ S ↔ q + 1 ∉ S) := by
    intro q hq1 hq2
    have : q ∈ omega n S := by
      rw [h, mem_Icc]
      omega
    exact (mem_filter.1 this).2
  have key : ∀ q, 1 ≤ q → q ≤ n - 1 → (q ∈ S ↔ (Odd q ↔ 1 ∈ S)) := by
    intro q hq1 hq2
    induction q with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have := hstep k hk (by omega)
        rw [ih hk (by omega)] at this
        rw [Nat.odd_add_one]
        tauto
  by_cases h1 : 1 ∈ S
  · left
    ext q
    simp only [mem_filter, mem_Icc]
    constructor
    · intro hq
      have := mem_Icc.1 (hS hq)
      exact ⟨this, ((key q this.1 this.2).1 hq).2 h1⟩
    · rintro ⟨hq, ho⟩
      exact (key q hq.1 hq.2).2 (iff_of_true ho h1)
  · right
    ext q
    simp only [mem_filter, mem_Icc, ← Nat.not_odd_iff_even]
    constructor
    · intro hq
      have := mem_Icc.1 (hS hq)
      exact ⟨this, fun ho => h1 (((key q this.1 this.2).1 hq).1 ho)⟩
    · rintro ⟨hq, ho⟩
      exact (key q hq.1 hq.2).2 (iff_of_false ho h1)

/-- Equation (1.65): `ω(S) = [n - 2]` exactly when `S` is the set of odd or of even elements of
`[n - 1]`. -/
@[enumerative_combinatorics "lem_1_6_p61_omega_full"]
theorem omega_eq_Icc_iff {S : Finset ℕ} (hS : S ⊆ Icc 1 (n - 1)) :
    omega n S = Icc 1 (n - 2) ↔
      S = (Icc 1 (n - 1)).filter Odd ∨ S = (Icc 1 (n - 1)).filter Even := by
  refine ⟨eq_filter_odd_or_even_of_omega_eq_Icc hS, ?_⟩
  rintro (rfl | rfl) <;> ext q <;>
    simp only [omega, mem_filter, mem_Icc, and_iff_left_iff_imp, Nat.odd_add_one,
      Nat.even_add_one] <;>
    intro hq <;> constructor
  all_goals first
    | rintro ⟨-, h⟩ ⟨-, h'⟩
      exact h' h
    | intro h
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      by_contra ho
      exact h ⟨⟨by omega, by omega⟩, ho⟩

/-- `β_n(S) = 0` when `S ⊄ [n - 1]`. -/
theorem betaDes_eq_zero_of_not_subset {S : Finset ℕ} (hS : ¬ S ⊆ Icc 1 (n - 1)) :
    betaDes n S = 0 := by
  rw [betaDes, card_eq_zero, filter_eq_empty_iff]
  rintro w - rfl
  exact hS (descentSet_subset_Icc _)

/-- There is an alternating permutation of `[n]`: `E_n > 0`. -/
theorem eulerNumber_pos (n : ℕ) : 0 < eulerNumber n := by
  obtain ⟨v, ⟨-, hv⟩, -⟩ := existsUnique_isAlternating_mem_mClass (1 : Equiv.Perm (Fin n))
  exact card_pos.2 ⟨v, mem_filter.2 ⟨mem_univ _, hv⟩⟩

/-- `S_w = {i - 1 : a_i has two successors in M(w)}`. -/
@[enumerative_combinatorics "def_1_6_p61_d_positions"]
def dPositions (w : Equiv.Perm (Fin n)) : Finset ℕ :=
  (univ.filter fun i : Fin n =>
    childPattern ((w i).val + 1) (minMaxTree (permWord w)) = some (true, true)).image Fin.val

section CDIndex

/-- `q ∈ S_w` exactly when the `q`-th entry of `minMaxPatterns w` is `(true, true)`. -/
theorem mem_dPositions_iff (w : Equiv.Perm (Fin n)) (q : ℕ) :
    q ∈ dPositions w ↔ (minMaxPatterns w)[q]? = some (true, true) := by
  simp only [dPositions, mem_image, mem_filter, mem_univ, true_and, childPattern_eq_minMaxPatterns]
  refine ⟨fun ⟨_, h, hi⟩ => hi ▸ h, fun h => ⟨⟨q, ?_⟩, h, rfl⟩⟩
  simpa [length_minMaxPatterns] using (List.getElem?_eq_some_iff.1 h).1

/-- `S_w ⊆ ω(S)` says that `S` is one of the descent sets of the class `[w]`. -/
theorem dPositions_subset_omega_iff (hn : n ≠ 0) (w : Equiv.Perm (Fin n)) {S : Finset ℕ}
    (hS : S ⊆ Icc 1 (n - 1)) : dPositions w ⊆ omega n S ↔ S ∈ descentClassSets w := by
  rw [descentClassSets, mem_filter, mem_powerset]
  simp only [hS, true_and]
  constructor
  · intro H i _ hi
    exact (mem_filter.1 (H ((mem_dPositions_iff w i).2 hi))).2
  · intro H q hq
    rw [mem_dPositions_iff] at hq
    have hb := (isMinMaxPatterns_minMaxPatterns hn w).bounds_of_two q hq
    rw [length_minMaxPatterns] at hb
    exact mem_filter.2 ⟨mem_Icc.2 ⟨hb.1, by omega⟩, H q (by omega) hq⟩

/-- The number of `v ∈ [w]` with `D(v) = S` is `1` if `S_w ⊆ ω(S)` and `0` otherwise. -/
theorem card_filter_mClass_descentSet_eq (w : Equiv.Perm (Fin n)) {S : Finset ℕ}
    (hS : S ⊆ Icc 1 (n - 1)) :
    ((mClass w).filter fun v : Equiv.Perm (Fin n) => descentSet ⇑v = S).card =
      if dPositions w ⊆ omega n S then 1 else 0 := by
  rcases eq_or_ne n 0 with hn | hn
  · subst hn
    have hS0 : S = ∅ := by simpa using hS
    have hD : dPositions w = ∅ := by ext q; simp [dPositions]
    have hDw : descentSet ⇑w = S := by rw [hS0]; ext q; simp [descentSet]
    rw [mClass_eq_singleton_of_eq_zero rfl, hD, if_pos (empty_subset _), filter_singleton,
      if_pos hDw, card_singleton]
  · by_cases hX : S ∈ descentClassSets w
    · rw [if_pos ((dPositions_subset_omega_iff hn w hS).2 hX), card_eq_one]
      obtain ⟨v, hv, huniq⟩ := existsUnique_mem_mClass_descentSet_eq hn w hX
      refine ⟨v, ?_⟩
      ext u
      simp only [mem_filter, mem_singleton]
      exact ⟨huniq u, fun h => h ▸ hv⟩
    · rw [if_neg (mt (dPositions_subset_omega_iff hn w hS).1 hX), card_eq_zero,
        filter_eq_empty_iff]
      intro v hv hD
      exact hX (hD ▸ descentSet_mem_descentClassSets hv)

end CDIndex

/-- `β_n(S)` counts the alternating `w ∈ S_n` with `S_w ⊆ ω(S)`. -/
@[enumerative_combinatorics "lem_1_6_p61_beta_count"]
theorem betaDes_eq_card_dPositions {S : Finset ℕ} (hS : S ⊆ Icc 1 (n - 1)) :
    betaDes n S =
      (univ.filter fun w : Equiv.Perm (Fin n) =>
        IsAlternating ⇑w ∧ dPositions w ⊆ omega n S).card := by
  classical
  set A := univ.filter fun w : Equiv.Perm (Fin n) => IsAlternating ⇑w
  have hcover : (univ.filter fun v : Equiv.Perm (Fin n) => descentSet ⇑v = S) =
      A.biUnion fun w => (mClass w).filter fun v : Equiv.Perm (Fin n) => descentSet ⇑v = S := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, A]
    refine ⟨fun hv => ?_, fun ⟨_, _, _, hv⟩ => hv⟩
    obtain ⟨u, ⟨hu, hua⟩, -⟩ := existsUnique_isAlternating_mem_mClass v
    exact ⟨u, hua, mem_mClass_comm hu, hv⟩
  have hdisj : (A : Set (Equiv.Perm (Fin n))).PairwiseDisjoint
      fun w => (mClass w).filter fun v : Equiv.Perm (Fin n) => descentSet ⇑v = S := by
    intro u hu u' hu' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv hv'
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, A] at hu hu'
    obtain ⟨x, -, hx⟩ := existsUnique_isAlternating_mem_mClass v
    exact hne ((hx u ⟨mem_mClass_comm (mem_filter.1 hv).1, hu⟩).trans
      (hx u' ⟨mem_mClass_comm (mem_filter.1 hv').1, hu'⟩).symm)
  rw [betaDes, hcover, card_biUnion hdisj]
  simp only [card_filter_mClass_descentSet_eq _ hS]
  rw [← Finset.card_filter, Finset.filter_filter]

/-! ### A permutation with a single `d` -/

section CDIndex

/-- `minMaxTreeAux f l` does not depend on the fuel `f` once `f` is at least the length of `l`. -/
theorem minMaxTreeAux_congr : ∀ (f₁ f₂ : ℕ) (l : List ℕ), l.length ≤ f₁ → l.length ≤ f₂ →
    minMaxTreeAux f₁ l = minMaxTreeAux f₂ l
  | 0, f₂, l, h₁, _ => by
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h₁)]
    cases f₂ <;> rfl
  | f₁ + 1, 0, l, _, h₂ => by
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h₂)]; rfl
  | f₁ + 1, f₂ + 1, l, h₁, h₂ => by
    rcases hmn : l.min? with _ | mn
    · simp only [minMaxTreeAux, hmn]
    rcases hmx : l.max? with _ | mx
    · simp only [minMaxTreeAux, hmn, hmx]
    have hmem : mn ∈ l := (List.min?_eq_some_iff.1 hmn).1
    have hj : min (l.idxOf mn) (l.idxOf mx) < l.length :=
      lt_of_le_of_lt (min_le_left _ _) (List.idxOf_lt_length_of_mem hmem)
    simp only [minMaxTreeAux, hmn, hmx]
    rw [minMaxTreeAux_congr f₁ f₂ _ (by simp; omega) (by simp; omega),
      minMaxTreeAux_congr f₁ f₂ (List.drop _ l) (by simp; omega) (by simp; omega)]

/-- With fuel at least the length of `l`, `minMaxTreeAux` computes `minMaxTree l`. -/
theorem minMaxTreeAux_eq {fuel : ℕ} {l : List ℕ} (h : l.length ≤ fuel) :
    minMaxTreeAux fuel l = minMaxTree l :=
  minMaxTreeAux_congr _ _ _ h le_rfl

/-- If `a` is smaller than every later letter, it is the root of `M(a ⋯)`, with no left
successor. -/
theorem minMaxTree_cons_of_lt {a : ℕ} {rest : List ℕ} (h : ∀ x ∈ rest, a < x) :
    minMaxTree (a :: rest) = .node a .nil (minMaxTree rest) := by
  have hmn : (a :: rest).min? = some a :=
    List.min?_eq_some_iff.2 ⟨List.mem_cons_self, by
      intro b hb; rcases List.mem_cons.1 hb with rfl | hb; · exact le_rfl
      · exact (h b hb).le⟩
  obtain ⟨mx, hmx⟩ := Option.ne_none_iff_exists'.1
    (mt List.max?_eq_none_iff.1 (List.cons_ne_nil a rest))
  simp only [minMaxTree, List.length_cons, minMaxTreeAux, hmn, hmx, List.idxOf_cons_self,
    Nat.zero_min, List.take_zero]
  cases rest.length <;> rfl

/-- The min-max tree of a nonempty word has a vertex. -/
theorem isNonemptyTree_minMaxTree {l : List ℕ} (hl : l ≠ []) :
    isNonemptyTree (minMaxTree l) = true := by
  rw [← Bool.not_eq_false, isNonemptyTree_eq_false_iff, symmOrder_minMaxTree_eq_self]
  exact hl

/-- In `M(P T)`, with `P` increasing and below every letter of `T`, the vertices of `P` have no
left successor and the tree of `T` sits at the end. -/
theorem childPatterns_minMaxTree_append (P T : List ℕ) (hP : P.Pairwise (· < ·))
    (hPT : ∀ a ∈ P, ∀ b ∈ T, a < b) (q : ℕ) :
    (childPatterns (minMaxTree (P ++ T)))[q]? = some (true, true) ↔
      P.length ≤ q ∧ (childPatterns (minMaxTree T))[q - P.length]? = some (true, true) := by
  induction P generalizing q with
  | nil => simp
  | cons a P ih =>
    rw [List.pairwise_cons] at hP
    have hlt : ∀ x ∈ P ++ T, a < x := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hP.1 x hx
      · exact hPT a List.mem_cons_self x hx
    rw [List.cons_append, minMaxTree_cons_of_lt hlt]
    simp only [childPatterns, List.nil_append, isNonemptyTree, List.length_cons]
    rcases q with _ | q
    · simp
    · rw [List.getElem?_cons_succ,
        ih hP.2 (fun x hx y hy => hPT x (List.mem_cons_of_mem _ hx) y hy)]
      rw [show q + 1 - (P.length + 1) = q - P.length by omega]
      exact and_congr_left fun _ => by omega

/-- An increasing word has no vertex with two successors in its min-max tree. -/
theorem childPatterns_minMaxTree_of_pairwise {R : List ℕ} (hR : R.Pairwise (· < ·)) (q : ℕ) :
    (childPatterns (minMaxTree R))[q]? ≠ some (true, true) := by
  have := childPatterns_minMaxTree_append R [] hR (by simp) q
  rw [List.append_nil] at this
  rw [Ne, this]
  simp [minMaxTree_nil, childPatterns]

/-- `M((i + 1) i R)`, for `R` increasing and above `i + 1`, has root `i` with two successors. -/
theorem childPatterns_minMaxTree_swap_cons {i : ℕ} {R : List ℕ} (hR : R.Pairwise (· < ·))
    (hR0 : R ≠ []) (hRi : ∀ x ∈ R, i + 1 < x) (q : ℕ) :
    (childPatterns (minMaxTree ((i + 1) :: i :: R)))[q]? = some (true, true) ↔ q = 1 := by
  have hmn : ((i + 1) :: i :: R).min? = some i := by
    refine List.min?_eq_some_iff.2 ⟨by simp, ?_⟩
    intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · omega
    · exact le_rfl
    · have := hRi b hb; omega
  obtain ⟨mx, hmx⟩ := Option.ne_none_iff_exists'.1
    (mt List.max?_eq_none_iff.1 (List.cons_ne_nil (i + 1) (i :: R)))
  have hmx' := List.max?_eq_some_iff.1 hmx
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil R hR0
  have hmxR : i + 1 < mx := lt_of_lt_of_le (hRi r hr) (hmx'.2 r (by simp [hr]))
  have hidx1 : ((i + 1) :: i :: R).idxOf i = 1 := by
    rw [List.idxOf_cons_ne _ (by simp), List.idxOf_cons_self]
  have hidx2 : 1 ≤ ((i + 1) :: i :: R).idxOf mx := by
    rw [List.idxOf_cons_ne _ (by simp; omega)]; omega
  have htree : minMaxTree ((i + 1) :: i :: R) =
      .node i (minMaxTree [i + 1]) (minMaxTree R) := by
    rw [minMaxTree, List.length_cons, minMaxTreeAux.eq_2]
    simp only [hmn, hmx, hidx1, Nat.min_eq_left hidx2]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.getD_cons_succ, List.getD_cons_zero]
    rw [minMaxTreeAux_eq (by simp), minMaxTreeAux_eq (by simp)]
  have h1 : minMaxTree [i + 1] = .node (i + 1) .nil .nil :=
    (minMaxTree_cons_of_lt (by simp)).trans rfl
  rw [htree, h1]
  simp only [childPatterns, List.nil_append, List.cons_append]
  rw [isNonemptyTree_minMaxTree hR0]
  rcases q with _ | _ | q
  · simp [isNonemptyTree]
  · simp [isNonemptyTree]
  · simp only [List.getElem?_cons_succ]
    simp only [show q + 1 + 1 = q + 2 by omega, show ¬ (q + 2 = 1) by omega, iff_false]
    exact childPatterns_minMaxTree_of_pairwise hR q

/-- The word of `y = 1 2 ⋯ (i - 1) (i + 1) i (i + 2) ⋯ n`. -/
theorem permWord_swap {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n - 2) :
    permWord (Equiv.swap (⟨i - 1, by omega⟩ : Fin n) ⟨i, by omega⟩) =
      List.range' 1 (i - 1) ++ ((i + 1) :: i :: List.range' (i + 2) (n - i - 1)) := by
  apply List.ext_getElem
  · simp [permWord]; omega
  · intro k h1 h2
    simp only [permWord, List.getElem_ofFn, List.getElem_append, Equiv.swap_apply_def,
      List.length_range']
    split_ifs with ha hb hc hc <;>
      simp_all only [List.length_append, List.length_range', List.length_cons, Fin.ext_iff,
        List.getElem_range', one_mul, add_tsub_cancel_of_le, Nat.add_eq_left, one_ne_zero,
        lt_add_iff_pos_right, Order.lt_add_one_iff, zero_le, tsub_self, List.getElem_cons,
        ↓reduceDIte, Nat.sub_add_cancel, Nat.right_eq_add,
        tsub_le_iff_right, Std.le_refl, Nat.sub_eq_zero_of_le, dite_eq_ite, right_eq_ite_iff,
        Nat.left_eq_add, imp_false] <;>
      (try split_ifs) <;> omega

/-- In `M(1 2 ⋯ (i - 1) (i + 1) i (i + 2) ⋯ n)` only the vertex `i` has two successors. -/
theorem dPositions_swap {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n - 2) :
    dPositions (Equiv.swap (⟨i - 1, by omega⟩ : Fin n) ⟨i, by omega⟩) = {i} := by
  ext q
  rw [mem_dPositions_iff, minMaxPatterns, permWord_swap hi hin, mem_singleton,
    childPatterns_minMaxTree_append _ _ List.pairwise_lt_range' (fun a ha b hb => by
      simp only [List.mem_range', List.mem_cons] at ha hb; omega),
    childPatterns_minMaxTree_swap_cons List.pairwise_lt_range' (by simp; omega)
      (fun x hx => by simp only [List.mem_range'] at hx; omega)]
  simp only [List.length_range']
  omega

end CDIndex

/-- For `1 ≤ i ≤ n - 2` some alternating `w ∈ S_n` has `S_w = {i}`. -/
@[enumerative_combinatorics "lem_1_6_p61_exists_d_single"]
theorem exists_isAlternating_dPositions_eq {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n - 2) :
    ∃ w : Equiv.Perm (Fin n), IsAlternating ⇑w ∧ dPositions w = {i} := by
  set y := Equiv.swap (⟨i - 1, by omega⟩ : Fin n) ⟨i, by omega⟩
  obtain ⟨w, ⟨hwy, hw⟩, -⟩ := existsUnique_isAlternating_mem_mClass y
  refine ⟨w, hw, ?_⟩
  rw [← dPositions_swap hi hin]
  ext q
  rw [mem_dPositions_iff, mem_dPositions_iff, minMaxPatterns_eq_of_mem_mClass hwy]

/-- Proposition 1.6.4: if `ω(S) ⊊ ω(T)` then `β_n(S) < β_n(T)`. -/
@[enumerative_combinatorics "prop_1_6_4"]
theorem betaDes_lt_of_omega_ssubset {S T : Finset ℕ} (hS : S ⊆ Icc 1 (n - 1))
    (hT : T ⊆ Icc 1 (n - 1)) (h : omega n S ⊂ omega n T) : betaDes n S < betaDes n T := by
  rw [betaDes_eq_card_dPositions hS, betaDes_eq_card_dPositions hT]
  obtain ⟨i, hiT, hiS⟩ := Finset.exists_of_ssubset h
  have hi : i ∈ Icc 1 (n - 2) := (mem_filter.1 hiT).1
  rw [mem_Icc] at hi
  obtain ⟨w, hw, hwi⟩ := exists_isAlternating_dPositions_eq (n := n) hi.1 hi.2
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (fun v hv => by
    simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact ⟨hv.1, hv.2.trans h.1⟩)]
  exact ⟨w, by simp [hw, hwi, hiT], by simp [hwi, hiS]⟩

/-- Corollary 1.6.5, first part: `β_n(S) ≤ E_n`. -/
@[enumerative_combinatorics "cor_1_6_5"]
theorem betaDes_le_eulerNumber (n : ℕ) (S : Finset ℕ) : betaDes n S ≤ eulerNumber n := by
  by_cases hS : S ⊆ Icc 1 (n - 1)
  · rw [betaDes_eq_card_dPositions hS, eulerNumber]
    exact card_le_card fun v hv => by
      simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact hv.1
  · rw [betaDes_eq_zero_of_not_subset hS]
    exact Nat.zero_le _

/-- Corollary 1.6.5, second part: `β_n(S) = E_n` exactly when `S` is the set of odd or of even
elements of `[n - 1]`. -/
@[enumerative_combinatorics "lem_1_6_p61_beta_eq_euler_iff"]
theorem betaDes_eq_eulerNumber_iff (n : ℕ) (S : Finset ℕ) :
    betaDes n S = eulerNumber n ↔
      S = (Icc 1 (n - 1)).filter Odd ∨ S = (Icc 1 (n - 1)).filter Even := by
  have hodd : betaDes n ((Icc 1 (n - 1)).filter Odd) = eulerNumber n := by
    simp only [betaDes, eulerNumber, isAlternating_iff_descentSet]
  have heven : betaDes n ((Icc 1 (n - 1)).filter Even) = eulerNumber n := by
    simp only [betaDes, eulerNumber_eq_card_isReverseAlternating,
      isReverseAlternating_iff_descentSet]
  refine ⟨fun h => ?_, fun h => h.elim (fun h => h ▸ hodd) fun h => h ▸ heven⟩
  by_contra hne
  by_cases hS : S ⊆ Icc 1 (n - 1)
  · have hA : (Icc 1 (n - 1)).filter Odd ⊆ Icc 1 (n - 1) := filter_subset _ _
    have hωA : omega n ((Icc 1 (n - 1)).filter Odd) = Icc 1 (n - 2) :=
      (omega_eq_Icc_iff hA).2 (Or.inl rfl)
    have hωS : omega n S ⊂ omega n ((Icc 1 (n - 1)).filter Odd) := by
      rw [hωA]
      exact Finset.ssubset_iff_subset_ne.2 ⟨filter_subset _ _, fun h' =>
        hne ((omega_eq_Icc_iff hS).1 h')⟩
    have := betaDes_lt_of_omega_ssubset hS hA hωS
    omega
  · rw [betaDes_eq_zero_of_not_subset hS] at h
    exact absurd h.symm (eulerNumber_pos n).ne'

end EnumerativeCombinatorics
