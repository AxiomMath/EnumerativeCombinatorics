/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.AlgebraicSeries.Basic
public import EnumerativeCombinatorics.AlgebraicSeries.DFinite

/-!
# Products of P-recursive functions

Section 6.4 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 193-195:

* `IsPRecursive.of_eq_div_mul`: `h = Rf` is P-recursive for `f` P-recursive and `R ∈ K(n)`,
  wherever `R(n)` is defined (pp. 193-194);
* `isPRecursive_iff_finiteDimensional_shiftSpan`: in characteristic `0`, `h` is P-recursive iff
  the `K(n)`-span `𝒢_h` of its shifted germs is finite-dimensional (p. 194);
* `IsPRecursive.mul`, `IsDFinite.hadamardProd`: Theorem 6.4.12, products of P-recursive
  functions are P-recursive, equivalently Hadamard products of D-finite series are D-finite.

The field `K` is arbitrary, as in the book, except where the germs are a `K(n)`-vector space.
-/

@[expose] public section

/-!
## D-finite series and P-recursive functions: definitions

The objects of Section 6.4 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
"D-Finite Generating Functions", beyond the span `derivSpan u` of the derivatives of `u`, the
D-finite series `IsDFinite` and the P-recursive functions `IsPRecursive` (pp. 187-188, in
`EnumerativeCombinatorics.Definitions`):

* the `K(n)`-algebra structure on germs at `∞` of functions `ℕ → K` in characteristic `0`
  (p. 194), through `ratFuncToGerm`, and the span `shiftSpan h` of the shifts of `h`.

Germs are Mathlib's `Filter.Germ (Filter.atTop : Filter ℕ) K`. The field `K(x)` acts on the
Laurent series `K((x))` through Mathlib's scoped instance `RatFunc.liftAlgebra`.
-/

namespace EnumerativeCombinatorics

open PowerSeries Polynomial Filter
open scoped RatFunc

variable {K : Type*} [Field K]

/-! ### Germs at infinity as a `K(n)`-algebra (p. 194) -/

/-- The germ `[n ↦ P(n)]` at `∞` of the function `ℕ → K` given by a polynomial `P ∈ K[n]`. -/
noncomputable def polyToGerm (K : Type*) [Field K] : K[X] →+* (atTop : Filter ℕ).Germ K :=
  (Germ.coeRingHom atTop).comp (RingHom.pi fun n : ℕ => Polynomial.evalRingHom (n : K))

/-- In characteristic `0` a nonzero polynomial has only finitely many zeros on `ℕ`, so its germ
at `∞` is invertible. -/
theorem polyToGerm_isUnit [CharZero K] {p : K[X]} (hp : p ≠ 0) : IsUnit (polyToGerm K p) := by
  have hfin : {n : ℕ | p.eval (n : K) = 0}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hp).preimage Nat.cast_injective.injOn
  have hev : ∀ᶠ n : ℕ in atTop, p.eval (n : K) ≠ 0 := by
    rw [← Nat.cofinite_eq_atTop]
    exact hfin.eventually_cofinite_notMem.mono fun n hn => hn
  refine isUnit_iff_exists_inv.mpr ⟨Germ.ofFun fun n : ℕ => (p.eval (n : K))⁻¹, ?_⟩
  change Germ.ofFun (fun n : ℕ => p.eval (n : K) * (p.eval (n : K))⁻¹) = Germ.ofFun (fun _ => 1)
  exact Germ.coe_eq.mpr (hev.mono fun n hn => by simp [hn])

/-- The `K(n)`-algebra structure on the germs at `∞` of functions `ℕ → K`, for `K` of
characteristic `0` (p. 194): a rational function `R = A/B ∈ K(n)` acts on a germ `[h]` by
`[Rh] = [n ↦ A(n)h(n)/B(n)]`, which is defined for all large `n` since `B` has only finitely
many zeros on `ℕ`. -/
@[enumerative_combinatorics "def_6_4_p194_germ_ratfunc_algebra"]
noncomputable def ratFuncToGerm (K : Type*) [Field K] [CharZero K] :
    RatFunc K →+* (atTop : Filter ℕ).Germ K :=
  IsLocalization.lift (M := nonZeroDivisors K[X]) (S := RatFunc K) (g := polyToGerm K) fun p =>
    polyToGerm_isUnit (nonZeroDivisors.ne_zero p.2)

/-- The germs at `∞` of functions `ℕ → K` form a `K(n)`-algebra via `ratFuncToGerm`. -/
noncomputable instance [CharZero K] : Algebra (RatFunc K) ((atTop : Filter ℕ).Germ K) :=
  (ratFuncToGerm K).toAlgebra

/-- The `K(n)`-span `𝒢_h = span_{K(n)}{[h(n)], [h(n + 1)], [h(n + 2)], …}` of the germs at `∞`
of the shifts of `h : ℕ → K`, for `K` of characteristic `0` (p. 194). -/
@[enumerative_combinatorics "def_6_4_p194_shift_span"]
noncomputable def shiftSpan [CharZero K] (h : ℕ → K) :
    Submodule (RatFunc K) ((atTop : Filter ℕ).Germ K) :=
  Submodule.span (RatFunc K)
    (Set.range fun i : ℕ => (Germ.ofFun fun n => h (n + i) : (atTop : Filter ℕ).Germ K))

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open PowerSeries Polynomial Filter
open scoped RatFunc

variable {K : Type*} [Field K]

/-- A recurrence (6.34) that holds for all `n ≥ N` makes `f` P-recursive (multiply it by
`n(n - 1)⋯(n - N + 1)`, as in the proof of Proposition 6.4.5; used on p. 194). -/
@[enumerative_combinatorics "lem_6_4_p194_isPRecursive_of_eventually"]
theorem isPRecursive_of_forall_ge (f : ℕ → K) {e N : ℕ} (P : Fin (e + 1) → K[X])
    (hP : P (Fin.last e) ≠ 0) (hrec : ∀ n ≥ N, ∑ i, (P i).eval (n : K) * f (n + i) = 0) :
    IsPRecursive f :=
  isPRecursive_of_forall_ge_of_exists_ne_zero f P ⟨_, hP⟩ hrec

/-- In characteristic `0`, a nonzero polynomial is nonzero at every large natural number. -/
theorem exists_forall_ge_eval_ne_zero [CharZero K] {B : K[X]} (hB : B ≠ 0) :
    ∃ N : ℕ, ∀ m ≥ N, B.eval (m : K) ≠ 0 := by
  have hfin : {n : ℕ | B.eval (n : K) = 0}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hB).preimage Nat.cast_injective.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  exact ⟨N + 1, fun m hm hB0 => by have := hN hB0; omega⟩

/-- To show that `f : ℕ → K` is P-recursive it suffices to do so in characteristic `0`: in
characteristic `p` every function is P-recursive (`isPRecursive_of_charP`). -/
theorem isPRecursive_of_charZero_imp {f : ℕ → K} (H : CharZero K → IsPRecursive f) :
    IsPRecursive f := by
  rcases CharP.exists K with ⟨p, hp⟩
  rcases CharP.char_is_prime_or_zero K p with hpp | hp0
  · have : Fact p.Prime := ⟨hpp⟩
    exact isPRecursive_of_charP p f
  · subst hp0
    exact H ((CharP.charP_zero_iff_charZero K).mp hp)

/-- Let `f : ℕ → K` be P-recursive and `R = A/B ∈ K(n)` with `A, B ∈ K[n]`, `B ≠ 0`. If
`h : ℕ → K` satisfies `h(n) = A(n)f(n)/B(n)` for every `n` with `B(n) ≠ 0`, then `h` is
P-recursive (pp. 193-194). -/
@[enumerative_combinatorics "lem_6_4_p194_ratFunc_mul_isPRecursive"]
theorem IsPRecursive.of_eq_div_mul {f h : ℕ → K} (hf : IsPRecursive f) {A B : K[X]}
    (hB : B ≠ 0) (hh : ∀ n : ℕ, B.eval (n : K) ≠ 0 → h n = A.eval (n : K) / B.eval (n : K) * f n) :
    IsPRecursive h := by
  have hstar : ∀ m : ℕ, B.eval (m : K) ≠ 0 → B.eval (m : K) * h m = A.eval (m : K) * f m := by
    intro m hm
    rw [hh m hm]
    field_simp
  by_cases hA : A = 0
  · refine ⟨0, fun _ => B, hB, fun n => ?_⟩
    rw [Fin.sum_univ_one, Fin.val_zero, add_zero]
    by_cases hm : B.eval (n : K) = 0
    · rw [hm, zero_mul]
    · rw [hstar n hm, hA, eval_zero, zero_mul]
  refine isPRecursive_of_charZero_imp fun _ => ?_
  obtain ⟨e, P, hPe, hrec⟩ := hf
  obtain ⟨N, hN⟩ := exists_forall_ge_eval_ne_zero hB
  have hT0 : ∀ (c : ℕ) (Q : K[X]), Q ≠ 0 → Q.comp (Polynomial.X + Polynomial.C (c : K)) ≠ 0 :=
    fun c Q hQ h0 => hQ (comp_X_add_C_eq_zero_iff.mp h0)
  have hT : ∀ (c : ℕ) (Q : K[X]) (m : ℕ),
      (Q.comp (Polynomial.X + Polynomial.C (c : K))).eval (m : K) = Q.eval ((m + c : ℕ) : K) := by
    intro c Q m
    simp
  let Q : Fin (e + 1) → K[X] := fun i =>
    P i * (B.comp (Polynomial.X + Polynomial.C ((i : ℕ) : K))) *
      ∏ j ∈ Finset.univ.erase i, A.comp (Polynomial.X + Polynomial.C ((j : ℕ) : K))
  refine isPRecursive_of_forall_ge h Q (N := N) ?_ ?_
  · exact mul_ne_zero (mul_ne_zero hPe (hT0 _ _ hB))
      (Finset.prod_ne_zero_iff.mpr fun j _ => hT0 _ _ hA)
  · intro n hn
    have key : ∀ i : Fin (e + 1), (Q i).eval (n : K) * h (n + i) =
        (∏ j : Fin (e + 1), A.eval ((n + (j : ℕ) : ℕ) : K)) *
          ((P i).eval (n : K) * f (n + i)) := by
      intro i
      simp only [Q, eval_mul, eval_prod, hT]
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin (e + 1) => A.eval ((n + j : ℕ) : K))
        (Finset.mem_univ i)]
      linear_combination ((P i).eval (n : K) * ∏ j ∈ Finset.univ.erase i,
        A.eval ((n + j : ℕ) : K)) * hstar (n + i) (hN _ (by omega))
    rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, hrec n, mul_zero]

/-- The germ `ρ(P)` of a polynomial `P ∈ K[n] ⊆ K(n)` is the germ of `n ↦ P(n)`. -/
theorem ratFuncToGerm_algebraMap [CharZero K] (P : K[X]) :
    ratFuncToGerm K (algebraMap K[X] (RatFunc K) P) =
      (Germ.ofFun fun n : ℕ => P.eval (n : K) : (atTop : Filter ℕ).Germ K) :=
  IsLocalization.lift_eq _ _

/-- A polynomial `P ∈ K[n] ⊆ K(n)` acts on a germ `[g]` as `[n ↦ P(n) g(n)]`. -/
theorem algebraMap_smul_germ [CharZero K] (P : K[X]) (g : ℕ → K) :
    (algebraMap K[X] (RatFunc K) P) • (Germ.ofFun g : (atTop : Filter ℕ).Germ K) =
      Germ.ofFun fun n : ℕ => P.eval (n : K) * g n := by
  rw [Algebra.smul_def]
  change ratFuncToGerm K _ * _ = _
  rw [ratFuncToGerm_algebraMap]
  rfl

/-- In characteristic `0`, the span `𝒢_h` of the shifted germs of a P-recursive `h` is
finite-dimensional over `K(n)` (p. 194). -/
theorem IsPRecursive.finiteDimensional_shiftSpan [CharZero K] {h : ℕ → K} (hh : IsPRecursive h) :
    FiniteDimensional (RatFunc K) (shiftSpan h) := by
  set v : ℕ → (atTop : Filter ℕ).Germ K := fun j => Germ.ofFun fun n => h (n + j) with hv
  obtain ⟨e, P, hPe, hrec⟩ := hh
  set W := Submodule.span (RatFunc K) (Set.range fun i : Fin e => v i)
  have hmem : ∀ j, v j ∈ W := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases lt_or_ge j e with hj | hj
      · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + e := ⟨j - e, by omega⟩
        let c : Fin (e + 1) → RatFunc K := fun i =>
          algebraMap K[X] (RatFunc K) ((P i).comp (Polynomial.X + Polynomial.C (k : K)))
        have hrel : ∑ i, c i • v (k + i) = 0 := by
          simp only [c, hv, algebraMap_smul_germ]
          rw [← Germ.coe_sum, Finset.sum_fn]
          have : (fun n : ℕ => ∑ i : Fin (e + 1),
              ((P i).comp (Polynomial.X + Polynomial.C (k : K))).eval (n : K) *
                h (n + (k + i))) = fun _ => 0 := by
            funext n
            simpa [add_assoc] using hrec (n + k)
          rw [this]
          rfl
        rw [Fin.sum_univ_castSucc] at hrel
        have hc : c (Fin.last e) ≠ 0 := by
          simp only [c]
          rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K)),
            comp_X_add_C_eq_zero_iff]
          exact hPe
        have hlast : c (Fin.last e) • v (k + e) =
            -∑ i : Fin e, c (Fin.castSucc i) • v (k + i) := by
          rw [eq_neg_iff_add_eq_zero, add_comm]
          simpa using hrel
        rw [← inv_smul_smul₀ hc (v (k + e)), hlast]
        refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => ?_))
        exact Submodule.smul_mem _ _ (ih _ (by omega))
  have : FiniteDimensional (RatFunc K) W :=
    FiniteDimensional.span_of_finite (RatFunc K) (Set.finite_range _)
  refine Submodule.finiteDimensional_of_le (S₂ := W) ?_
  rw [shiftSpan, Submodule.span_le, Set.range_subset_iff]
  exact hmem

/-- In characteristic `0`, `h : ℕ → K` is P-recursive if the span `𝒢_h` of its shifted germs is
finite-dimensional over `K(n)` (p. 194). -/
theorem isPRecursive_of_finiteDimensional_shiftSpan [CharZero K] {h : ℕ → K}
    [FiniteDimensional (RatFunc K) (shiftSpan h)] : IsPRecursive h := by
  set v : ℕ → (atTop : Filter ℕ).Germ K := fun j => Germ.ofFun fun n => h (n + j) with hv
  let w : ℕ → shiftSpan h := fun j => ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
  obtain ⟨s, c, hsum, i₀, hi₀, hc₀⟩ :=
    not_linearIndependent_iff.mp
      (Module.Finite.not_linearIndependent_of_infinite (R := RatFunc K) w)
  have hsum' : ∑ i ∈ s, c i • v i = 0 := by simpa [w] using congrArg Subtype.val hsum
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors K[X]) s c
  classical
  let P : ℕ → K[X] := fun i => if hi : i ∈ s then (hb i hi).choose else 0
  have hP : ∀ i ∈ s, algebraMap K[X] (RatFunc K) (P i) = (b : K[X]) • c i := by
    intro i hi
    simp only [P, dif_pos hi]
    exact (hb i hi).choose_spec
  have hbne : algebraMap K[X] (RatFunc K) (b : K[X]) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))]
    exact nonZeroDivisors.ne_zero b.2
  have hP₀ : P i₀ ≠ 0 := by
    intro h0
    have := hP i₀ hi₀
    rw [h0, map_zero, Algebra.smul_def] at this
    exact mul_ne_zero hbne hc₀ this.symm
  have hrelP : ∑ i ∈ s, algebraMap K[X] (RatFunc K) (P i) • v i = 0 := by
    rw [Finset.sum_congr rfl fun i hi => by rw [hP i hi]]
    simp only [Algebra.smul_def (R := K[X]), mul_smul]
    rw [← Finset.smul_sum, hsum', smul_zero]
  have hgerm : (Germ.ofFun (fun n => ∑ i ∈ s, (P i).eval (n : K) * h (n + i)) :
      (atTop : Filter ℕ).Germ K) = Germ.ofFun (fun _ => 0) := by
    rw [← Finset.sum_fn, Germ.coe_sum]
    simp only [hv, algebraMap_smul_germ] at hrelP
    rw [hrelP]
    rfl
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Germ.coe_eq.mp hgerm)
  set E := s.sup id
  have hsE : s ⊆ Finset.range (E + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hoff : ∀ i, i ∉ s → P i = 0 := fun i hi => by simp [P, hi]
  refine isPRecursive_of_forall_ge_of_exists_ne_zero h (e := E) (N := N)
    (fun i => P i) ⟨⟨i₀, Finset.mem_range.mp (hsE hi₀)⟩, hP₀⟩ fun n hn => ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => (P i).eval (n : K) * h (n + i)) (E + 1),
    ← Finset.sum_subset hsE fun i _ hi => by rw [hoff i hi, eval_zero, zero_mul]]
  exact hN n hn

/-- If `K` has characteristic `0`, a function `h : ℕ → K` is P-recursive if and only if
`𝒢_h = span_{K(n)}{[h(n)], [h(n + 1)], …}` is finite-dimensional over `K(n)` (p. 194). -/
@[enumerative_combinatorics "lem_6_4_p194_isPRecursive_iff_shiftSpan"]
theorem isPRecursive_iff_finiteDimensional_shiftSpan [CharZero K] (h : ℕ → K) :
    IsPRecursive h ↔ FiniteDimensional (RatFunc K) (shiftSpan h) :=
  ⟨IsPRecursive.finiteDimensional_shiftSpan, fun _ => isPRecursive_of_finiteDimensional_shiftSpan⟩

/-- **Theorem 6.4.12.** If `f, g : ℕ → K` are P-recursive, then so is their product `fg`. -/
@[enumerative_combinatorics "thm_6_4_12a"]
theorem IsPRecursive.mul {f g : ℕ → K} (hf : IsPRecursive f) (hg : IsPRecursive g) :
    IsPRecursive (f * g) := by
  refine isPRecursive_of_charZero_imp fun _ => ?_
  rw [isPRecursive_iff_finiteDimensional_shiftSpan] at hf hg ⊢
  have := (Submodule.fg_iff_finiteDimensional (shiftSpan f * shiftSpan g)).mp
    (((Submodule.fg_iff_finiteDimensional _).mpr hf).mul
      ((Submodule.fg_iff_finiteDimensional _).mpr hg))
  refine Submodule.finiteDimensional_of_le (S₂ := shiftSpan f * shiftSpan g) ?_
  rw [shiftSpan, Submodule.span_le, Set.range_subset_iff]
  exact fun j => Submodule.mul_mem_mul (M := shiftSpan f) (N := shiftSpan g)
    (Submodule.subset_span (Set.mem_range_self j)) (Submodule.subset_span (Set.mem_range_self j))

/-- **Theorem 6.4.12** (equivalent form). If `u, v ∈ K[[x]]` are D-finite, then so is their
Hadamard product `u ∗ v`. -/
@[enumerative_combinatorics "thm_6_4_12b"]
theorem IsDFinite.hadamardProd {u v : K⟦X⟧} (hu : IsDFinite u) (hv : IsDFinite v) :
    IsDFinite (EnumerativeCombinatorics.hadamardProd u v) := by
  have key : ∀ w : K⟦X⟧, IsDFinite w → IsPRecursive fun n => coeff n w := fun w hw => by
    rw [← isDFinite_mk_iff_isPRecursive]
    rwa [show PowerSeries.mk (fun n => coeff n w) = w from PowerSeries.ext fun n => by simp]
  exact (isDFinite_mk_iff_isPRecursive _).mpr ((key u hu).mul (key v hv))

end EnumerativeCombinatorics
