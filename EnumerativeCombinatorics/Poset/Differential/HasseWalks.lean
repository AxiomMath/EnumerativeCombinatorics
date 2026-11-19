/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.PowerSeries.Basic
public import EnumerativeCombinatorics.Poset.Differential.UpDownOperator
public import EnumerativeCombinatorics.PowerSeries.ExpSubstMul

/-!
# Differential posets: Hasse walks and generating functions (Section 3.21)

Enumerative applications of the up and down operators of an `r`-differential poset, from
Section 3.21 of Stanley, *Enumerative Combinatorics* Vol. 1: closed Hasse walks have even length
in a graded poset; the numbers `κ_ℓ` of closed Hasse walks at `0̂` (Theorem 3.21.7); the identity
`∑_{t ∈ P_n} e(t)² = rⁿ n!` (Theorem 3.21.8); the operator identities (3.107)–(3.109)
(Theorem 3.21.9); the exponential generating functions of `α(0 → n)` and `δ_n`
(Theorem 3.21.10); and the generating function of `α(n → n + k)` (Theorem 3.21.11), via the
functional equation (3.111).

The tools: how `seriesAction` interacts with products, a uniqueness principle for solutions of
`(n + 1) vₙ₊₁ = T vₙ`, and the coefficients of `E · e^{Vx}` applied to a vector for a scalar
series `E`.

Exponentials of scalar series are `(PowerSeries.exp ℚ).subst G`, lifted to operator coefficients
by `PowerSeries.map (algebraMap ℚ (Module.End ℚ (α → ℚ)))`; `P̄` is the vector `1 : α → ℚ`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open PowerSeries

section Action

variable {K α : Type*} [CommRing K]

/-- Two operator-valued series act equally on `v` if and only if their coefficients agree on
`v`. -/
theorem seriesAction_eq_seriesAction_iff {F G : PowerSeries (Module.End K (α → K))}
    {v : α → K} :
    seriesAction F v = seriesAction G v ↔ ∀ n, coeff n F v = coeff n G v := by
  constructor
  · intro h n
    funext t
    simpa [seriesAction] using congrArg (coeff n) (congrFun h t)
  · intro h
    funext t
    ext n
    simp [seriesAction, h n]

/-- The coefficient of `xⁿ` in `F G` applied to `v`. -/
theorem coeff_mul_apply (F G : PowerSeries (Module.End K (α → K))) (v : α → K) (n : ℕ) :
    coeff n (F * G) v =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 F (coeff p.2 G v) := by
  rw [coeff_mul, LinearMap.sum_apply]
  rfl

/-- The action of `F G` on `v` only depends on the action of `G` on `v`. -/
theorem seriesAction_mul_congr (F : PowerSeries (Module.End K (α → K)))
    {G G' : PowerSeries (Module.End K (α → K))} {v : α → K}
    (h : seriesAction G v = seriesAction G' v) :
    seriesAction (F * G) v = seriesAction (F * G') v := by
  rw [seriesAction_eq_seriesAction_iff] at h ⊢
  intro n
  simp only [coeff_mul_apply, h]

end Action

section Exp

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- A series with scalar coefficients commutes with every operator-valued series. -/
theorem map_algebraMap_mul_comm (E : PowerSeries ℚ) (F : PowerSeries A) :
    PowerSeries.map (algebraMap ℚ A) E * F = F * PowerSeries.map (algebraMap ℚ A) E := by
  ext n
  rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [Algebra.commutes]

/-- `e^{ax} e^{ax} = e^{2ax}`. -/
theorem expSeries_mul_self (a : A) : expSeries a * expSeries a = expSeries (2 • a) := by
  ext n
  have key := congrArg (coeff n)
    (exp_mul_exp_eq_exp_add (A := ℚ) 1 1)
  simp only [coeff_mul, coeff_rescale, coeff_exp, one_pow, one_mul, Algebra.algebraMap_self,
    RingHom.id_apply] at key
  rw [coeff_mul, coeff_expSeries, smul_pow, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  have : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      coeff p.1 (expSeries a) * coeff p.2 (expSeries a) =
        ((1 / (p.1.factorial : ℚ)) * (1 / p.2.factorial)) • a ^ n := by
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_expSeries, coeff_expSeries, smul_mul_smul_comm, ← pow_add, hp]
    simp
  rw [Finset.sum_congr rfl this, ← Finset.sum_smul, key]
  norm_num [mul_comm]

end Exp

section Ode

variable {α : Type*}

/-- Uniqueness of solutions of `(n + 1) vₙ₊₁ = T vₙ` with a given `v₀`, for the coefficient
vectors of two operator-valued series applied to `v`. -/
theorem seriesAction_eq_of_succ_smul {F G : PowerSeries (Module.End ℚ (α → ℚ))} {v : α → ℚ}
    (T : Module.End ℚ (α → ℚ)) (h0 : coeff 0 F v = coeff 0 G v)
    (hF : ∀ n, ((n + 1 : ℕ) : ℚ) • coeff (n + 1) F v = T (coeff n F v))
    (hG : ∀ n, ((n + 1 : ℕ) : ℚ) • coeff (n + 1) G v = T (coeff n G v)) :
    seriesAction F v = seriesAction G v := by
  rw [seriesAction_eq_seriesAction_iff]
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    have h1 := hF n
    rw [ih, ← hG n] at h1
    exact smul_right_injective _ (by positivity) h1

/-- `e^{ax}` solves `(n + 1) vₙ₊₁ = a vₙ`. -/
theorem succ_smul_coeff_expSeries_apply (a : Module.End ℚ (α → ℚ)) (v : α → ℚ) (n : ℕ) :
    ((n + 1 : ℕ) : ℚ) • coeff (n + 1) (expSeries a) v = a (coeff n (expSeries a) v) := by
  simp only [coeff_expSeries, LinearMap.smul_apply, map_smul, smul_smul, pow_succ',
    Module.End.mul_apply]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- The coefficient vectors of `E · e^{Vx}` applied to `v`, at `t`, are those of the scalar
series `E · ∑ⱼ (Vʲ v / j!)(t) xʲ`. -/
theorem coeff_map_mul_expSeries_apply (E : PowerSeries ℚ) (V : Module.End ℚ (α → ℚ))
    (v : α → ℚ) (t : α) (n : ℕ) :
    coeff n (PowerSeries.map (algebraMap ℚ (Module.End ℚ (α → ℚ))) E * expSeries V) v t =
      coeff n (E * PowerSeries.mk fun j => coeff j (expSeries V) v t) := by
  rw [coeff_mul_apply, coeff_mul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [Module.algebraMap_end_apply]

/-- If `T` acts on the vectors `wⱼ = Vʲ v / j!` as `T wⱼ = (j + 1) wⱼ₊₁ + b wⱼ + a wⱼ₋₁` and
`E' = (b + a x) E`, then `E · e^{Vx}` applied to `v` solves `(n + 1) vₙ₊₁ = T vₙ`. -/
theorem succ_smul_coeff_map_mul_expSeries_apply (E : PowerSeries ℚ)
    (V T : Module.End ℚ (α → ℚ)) (v : α → ℚ) (a b : ℚ)
    (hE : d⁄dX ℚ E = (C b + C a * X) * E)
    (hT : ∀ j, T (coeff j (expSeries V) v) =
      ((j + 1 : ℕ) : ℚ) • coeff (j + 1) (expSeries V) v + b • coeff j (expSeries V) v +
        a • (if j = 0 then 0 else coeff (j - 1) (expSeries V) v))
    (n : ℕ) :
    ((n + 1 : ℕ) : ℚ) • coeff (n + 1)
        (PowerSeries.map (algebraMap ℚ (Module.End ℚ (α → ℚ))) E * expSeries V) v =
      T (coeff n (PowerSeries.map (algebraMap ℚ (Module.End ℚ (α → ℚ))) E * expSeries V) v) := by
  funext t
  set W : PowerSeries ℚ := PowerSeries.mk fun j => coeff j (expSeries V) v t with hW
  have hZ : PowerSeries.mk (fun j => T (coeff j (expSeries V) v) t) =
      d⁄dX ℚ W + C b * W + C a * X * W := by
    ext j
    rw [coeff_mk, hT j, map_add, map_add, coeff_derivative, coeff_C_mul, mul_assoc, coeff_C_mul]
    rcases j with _ | j
    · rw [coeff_zero_X_mul]
      simp [hW, mul_comm]
    · rw [coeff_succ_X_mul]
      simp [hW, mul_comm]
  rw [Pi.smul_apply, coeff_map_mul_expSeries_apply, smul_eq_mul, coeff_mul_apply,
    map_sum, Finset.sum_apply]
  have hT' : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      (T (coeff p.1 (PowerSeries.map (algebraMap ℚ (Module.End ℚ (α → ℚ))) E)
        (coeff p.2 (expSeries V) v))) t =
      coeff n (E * PowerSeries.mk fun j => T (coeff j (expSeries V) v) t) := by
    rw [coeff_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [Module.algebraMap_end_apply]
  rw [hT', hZ, ← hW]
  have hd := coeff_derivative (E * W) n
  rw [Derivation.leibniz, hE, smul_eq_mul, smul_eq_mul] at hd
  push_cast
  rw [mul_comm, ← hd]
  congr 1
  ring

end Ode

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open PowerSeries

/-- In a graded poset, `ℓ + ρ(s) + ρ(t)` is even for every Hasse walk of length `ℓ` from `s`
to `t`. -/
theorem IsGraded.even_length_add_posetRank_add_posetRank {α : Type*} [PartialOrder α]
    (hgr : IsGraded α) {s t : α} (w : (SimpleGraph.hasse α).Walk s t) :
    Even (w.length + posetRank s + posetRank t) := by
  induction w with
  | nil => simp
  | cons hadj p ih =>
    rw [SimpleGraph.Walk.length_cons]
    obtain ⟨k, hk⟩ := ih
    rcases SimpleGraph.hasse_adj.1 hadj with h | h
    · rw [hgr.posetRank_covBy h] at hk
      exact ⟨k, by omega⟩
    · rw [hgr.posetRank_covBy h]
      exact ⟨k + 1, by omega⟩

/-- In a graded poset every closed Hasse walk has even length (p. 384). -/
@[enumerative_combinatorics "lem_3_21_p384_closed_even"]
theorem IsGraded.even_length_of_walk_hasse {α : Type*} [PartialOrder α] (hgr : IsGraded α)
    {s : α} (w : (SimpleGraph.hasse α).Walk s s) : Even w.length := by
  have h := hgr.even_length_add_posetRank_add_posetRank w
  rw [add_assoc, ← two_mul] at h
  exact (Nat.even_add.1 h).2 (even_two_mul _)

variable {α : Type*} [PartialOrder α] [OrderBot α] [LocallyFiniteOrder α] {r : ℕ}

omit [OrderBot α] [LocallyFiniteOrder α] in
/-- The Hasse neighbours of `s` are its lower and its upper covers. -/
theorem neighborSet_hasse (s : α) :
    (SimpleGraph.hasse α).neighborSet s = {u | u ⋖ s} ∪ {u | s ⋖ u} := by
  ext u
  simp [SimpleGraph.hasse_adj, or_comm]

/-- If every element has finitely many upper covers, every Hasse neighbourhood is finite. -/
theorem finite_neighborSet_hasse (hfin : ∀ t : α, {u | t ⋖ u}.Finite) (s : α) :
    ((SimpleGraph.hasse α).neighborSet s).Finite := by
  rw [neighborSet_hasse]
  exact (finite_setOf_covBy_left s).union (hfin s)

/-- The coefficient of `s` in `(U + D) g` is the sum of `g` over the Hasse neighbours of `s`. -/
theorem upOp_add_downOp_apply_eq_sum_neighborFinset (hfin : ∀ t : α, {u | t ⋖ u}.Finite)
    [(SimpleGraph.hasse α).LocallyFinite] (g : α → ℚ) (s : α) :
    (upOp ℚ α + downOp ℚ α) g s = ∑ u ∈ (SimpleGraph.hasse α).neighborFinset s, g u := by
  classical
  rw [LinearMap.add_apply, Pi.add_apply, upOp_apply, downOp_apply_of_finite g (hfin s),
    ← Finset.sum_union]
  · congr 1
    ext u
    simp [SimpleGraph.mem_neighborFinset, SimpleGraph.hasse_adj, or_comm]
  · rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h1 h2
    exact h1.lt.asymm h2.lt

/-- Walks of length `n + 1` from `u` to `v` are counted by first steps. -/
theorem _root_.SimpleGraph.natCard_walk_length_succ {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (u v : V) (n : ℕ) :
    Nat.card {w : G.Walk u v // w.length = n + 1} =
      ∑ x ∈ G.neighborFinset u, Nat.card {w : G.Walk x v // w.length = n} := by
  classical
  let f : (Σ x : G.neighborSet u, {w : G.Walk x v // w.length = n}) →
      {w : G.Walk u v // w.length = n + 1} :=
    fun p => ⟨SimpleGraph.Walk.cons ((G.mem_neighborSet u _).1 p.1.2) p.2.1, by simp [p.2.2]⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨x, hx⟩, ⟨p, hp⟩⟩ ⟨⟨y, hy⟩, ⟨q, hq⟩⟩ h
      simp only [f, Subtype.mk.injEq, SimpleGraph.Walk.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      cases eq_of_heq h
      rfl
    · rintro ⟨w, hw⟩
      cases w with
      | nil => simp at hw
      | cons h p => exact ⟨⟨⟨_, h⟩, ⟨p, by simpa using hw⟩⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma,
    Finset.sum_subtype (p := (· ∈ G.neighborSet u)) _ (fun x => G.mem_neighborFinset u x)]

/-- In a locally finite graph, there are finitely many walks of length `n` from `u`. -/
theorem _root_.SimpleGraph.finite_sigma_walk_length {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (n : ℕ) (u : V) : Finite (Σ v : V, {w : G.Walk u v // w.length = n}) := by
  induction n generalizing u with
  | zero =>
    refine @Finite.of_subsingleton _ ⟨?_⟩
    rintro ⟨t, w, hw⟩ ⟨t', w', hw'⟩
    cases w with
    | nil =>
      cases w' with
      | nil => rfl
      | cons _ _ => simp at hw'
    | cons _ _ => simp at hw
  | succ n ih =>
    let f : (Σ x : G.neighborSet u, Σ v : V, {w : G.Walk x v // w.length = n}) →
        Σ v : V, {w : G.Walk u v // w.length = n + 1} :=
      fun p => ⟨p.2.1, SimpleGraph.Walk.cons ((G.mem_neighborSet u _).1 p.1.2) p.2.2.1,
        by simp [p.2.2.2]⟩
    have hf : Function.Surjective f := by
      rintro ⟨t, w, hw⟩
      cases w with
      | nil => simp at hw
      | cons h p => exact ⟨⟨⟨_, h⟩, ⟨t, p, by simpa using hw⟩⟩, rfl⟩
    exact Finite.of_surjective f hf

/-- Walks of length `n + 1` from `u`, with any end, are counted by first steps. -/
theorem _root_.SimpleGraph.natCard_sigma_walk_length_succ {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (u : V) (n : ℕ) :
    Nat.card (Σ v : V, {w : G.Walk u v // w.length = n + 1}) =
      ∑ x ∈ G.neighborFinset u, Nat.card (Σ v : V, {w : G.Walk x v // w.length = n}) := by
  classical
  have := G.finite_sigma_walk_length n
  let f : (Σ x : G.neighborSet u, Σ v : V, {w : G.Walk x v // w.length = n}) →
      Σ v : V, {w : G.Walk u v // w.length = n + 1} :=
    fun p => ⟨p.2.1, SimpleGraph.Walk.cons ((G.mem_neighborSet u _).1 p.1.2) p.2.2.1,
        by simp [p.2.2.2]⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨x, hx⟩, ⟨t, p, hp⟩⟩ ⟨⟨y, hy⟩, ⟨t', q, hq⟩⟩ h
      simp only [f, Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have h' := congrArg Subtype.val (eq_of_heq h)
      simp only [SimpleGraph.Walk.cons.injEq] at h'
      obtain ⟨rfl, h'⟩ := h'
      cases eq_of_heq h'
      rfl
    · rintro ⟨t, w, hw⟩
      cases w with
      | nil => simp at hw
      | cons h p => exact ⟨⟨⟨_, h⟩, ⟨t, p, by simpa using hw⟩⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma,
    Finset.sum_subtype (p := (· ∈ G.neighborSet u)) _ (fun x => G.mem_neighborFinset u x)]

/-- If every element has finitely many upper covers, the coefficient of `s` in `(U + D)^ℓ t` is
the number of Hasse walks of length `ℓ` from `s` to `t` (p. 384:
`κ_ℓ = ⟨(U + D)^ℓ 0̂, 0̂⟩`). -/
@[enumerative_combinatorics "lem_3_21_p384_walk_count"]
theorem upOp_add_downOp_pow_single_apply [DecidableEq α]
    (hfin : ∀ t : α, {u | t ⋖ u}.Finite) (s t : α) (ℓ : ℕ) :
    ((upOp ℚ α + downOp ℚ α) ^ ℓ) (Pi.single t 1) s =
      (Nat.card {w : (SimpleGraph.hasse α).Walk s t // w.length = ℓ} : ℚ) := by
  let : (SimpleGraph.hasse α).LocallyFinite := fun s => (finite_neighborSet_hasse hfin s).fintype
  induction ℓ generalizing s with
  | zero =>
    rw [pow_zero, Module.End.one_apply]
    by_cases hst : s = t
    · subst hst
      rw [Pi.single_eq_same]
      have : Unique {w : (SimpleGraph.hasse α).Walk s s // w.length = 0} :=
        { default := ⟨.nil, rfl⟩
          uniq := by
            rintro ⟨w, hw⟩
            cases w with
            | nil => rfl
            | cons _ _ => simp at hw }
      rw [Nat.card_unique, Nat.cast_one]
    · rw [Pi.single_eq_of_ne hst]
      have : IsEmpty {w : (SimpleGraph.hasse α).Walk s t // w.length = 0} :=
        ⟨fun w => hst (SimpleGraph.Walk.eq_of_length_eq_zero w.2)⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
  | succ ℓ ih =>
    rw [pow_succ', Module.End.mul_apply, upOp_add_downOp_apply_eq_sum_neighborFinset hfin,
      SimpleGraph.natCard_walk_length_succ]
    push_cast
    exact Finset.sum_congr rfl fun x _ => ih x

/-- If every element has finitely many upper covers, the coefficient of `s` in `(U + D)^ℓ P̄` is
the number of Hasse walks of length `ℓ` starting at `s` (p. 386: `δ_n = ⟨(U + D)ⁿ P̄, 0̂⟩`). -/
@[enumerative_combinatorics "lem_3_21_p386_walks_from_count"]
theorem upOp_add_downOp_pow_one_apply (hfin : ∀ t : α, {u | t ⋖ u}.Finite) (s : α) (ℓ : ℕ) :
    ((upOp ℚ α + downOp ℚ α) ^ ℓ) 1 s =
      (Nat.card (Σ t : α, {w : (SimpleGraph.hasse α).Walk s t // w.length = ℓ}) : ℚ) := by
  let : (SimpleGraph.hasse α).LocallyFinite := fun s => (finite_neighborSet_hasse hfin s).fintype
  induction ℓ generalizing s with
  | zero =>
    have : Unique (Σ t : α, {w : (SimpleGraph.hasse α).Walk s t // w.length = 0}) :=
      { default := ⟨s, .nil, rfl⟩
        uniq := by
          rintro ⟨t, w, hw⟩
          cases w with
          | nil => rfl
          | cons _ _ => simp at hw }
    rw [pow_zero, Module.End.one_apply, Pi.one_apply, Nat.card_unique, Nat.cast_one]
  | succ ℓ ih =>
    rw [pow_succ', Module.End.mul_apply, upOp_add_downOp_apply_eq_sum_neighborFinset hfin,
      SimpleGraph.natCard_sigma_walk_length_succ]
    push_cast
    exact Finset.sum_congr rfl fun x _ => ih x

omit [OrderBot α] [LocallyFiniteOrder α] in
/-- If every element has finitely many upper covers, the coefficient of `t` in `Dᵏ P̄` is the
number of chains `t = t₀ ⋖ t₁ ⋖ ⋯ ⋖ tₖ` (p. 386: `α(0 → n) = ⟨Dⁿ P̄, 0̂⟩`). -/
@[enumerative_combinatorics "lem_3_21_p386_down_pow_one"]
theorem downOp_pow_one_apply (hfin : ∀ t : α, {u | t ⋖ u}.Finite) (t : α) (k : ℕ) :
    ((downOp ℚ α) ^ k) 1 t =
      (Nat.card {c : Fin (k + 1) → α // c 0 = t ∧ ∀ i : Fin k, c i.castSucc ⋖ c i.succ} : ℚ) := by
  rw [show (1 : α → ℚ) = fun _ => if True then 1 else 0 from rfl,
    downOp_pow_ite_apply hfin (fun _ => True)]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun c =>
    ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, trivial, h.2⟩⟩))

/-- The coefficient of `t` in `Uᵏ P̄` is the number of chains `t₀ ⋖ t₁ ⋖ ⋯ ⋖ tₖ = t` (used in
the proof of Theorem 3.21.11, p. 388). -/
@[enumerative_combinatorics "lem_3_21_p388_up_pow_one"]
theorem upOp_pow_one_apply (t : α) (k : ℕ) :
    ((upOp ℚ α) ^ k) 1 t =
      (Nat.card {c : Fin (k + 1) → α //
        c (Fin.last k) = t ∧ ∀ i : Fin k, c i.castSucc ⋖ c i.succ} : ℚ) := by
  rw [show (1 : α → ℚ) = fun _ => if True then 1 else 0 from rfl,
    upOp_pow_ite_apply (fun _ => True)]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun c =>
    ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩))

/-- Theorem 3.21.7 (odd case): in an `r`-differential poset, `κ_ℓ = 0` for odd `ℓ`. -/
@[enumerative_combinatorics "thm_3_21_7a"]
theorem IsDifferential.numClosedHasseWalks_of_odd (h : IsDifferential α r) {ℓ : ℕ}
    (hℓ : Odd ℓ) : numClosedHasseWalks α ℓ = 0 := by
  have : IsEmpty {w : (SimpleGraph.hasse α).Walk ⊥ ⊥ // w.length = ℓ} :=
    ⟨fun w => Nat.not_even_iff_odd.2 hℓ (w.2 ▸ h.isGraded.even_length_of_walk_hasse w.1)⟩
  exact Nat.card_of_isEmpty

/-- If `d a = a d + c` with `c` commuting with `a`, then `d a^(m+1) = a^(m+1) d + (m+1) c a^m`. -/
theorem mul_pow_succ_eq_of_mul_eq_add {R : Type*} [Ring R] {d a c : R} (hc : Commute c a)
    (hda : d * a = a * d + c) (m : ℕ) :
    d * a ^ (m + 1) = a ^ (m + 1) * d + (m + 1) • (c * a ^ m) := by
  induction m with
  | zero => simp [hda]
  | succ m ih =>
    rw [pow_succ a (m + 1), ← mul_assoc, ih, add_mul, mul_assoc, hda, mul_add, ← mul_assoc,
      ← pow_succ, smul_mul_assoc, mul_assoc, ← pow_succ, ((hc.pow_right (m + 1)).eq).symm,
      add_assoc, succ_nsmul _ (m + 1), add_comm (_ • _)]

omit [LocallyFiniteOrder α] in
/-- `D 0̂ = 0`, since `0̂` covers nothing. -/
theorem downOp_single_bot [DecidableEq α] (hfin : ∀ t : α, {u | t ⋖ u}.Finite) :
    downOp ℚ α (Pi.single ⊥ 1) = 0 := by
  ext t
  rw [downOp_apply_of_finite _ (hfin t), Pi.zero_apply]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu
  rw [Pi.single_apply, if_neg]
  rintro rfl
  exact not_lt_bot hu.lt

/-- The coefficient of `0̂` in `U g` is `0`. -/
theorem upOp_apply_bot (g : α → ℚ) : upOp ℚ α g ⊥ = 0 := by
  rw [upOp_apply]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu
  exact absurd hu.lt not_lt_bot

/-- Theorem 3.21.7: in an `r`-differential poset, `κ_{2n} = (2n - 1)!! rⁿ`. -/
@[enumerative_combinatorics "thm_3_21_7b"]
theorem IsDifferential.numClosedHasseWalks_two_mul (h : IsDifferential α r) (n : ℕ) :
    numClosedHasseWalks α (2 * n) = (2 * n - 1).doubleFactorial * r ^ n := by
  classical
  set A := upOp ℚ α + downOp ℚ α with hA
  set δ : α → ℚ := Pi.single ⊥ 1
  have hcomm := (isDifferential_iff_downOp_mul_upOp_sub (K := ℚ) r h.pos h.isGraded).1 h
  have hda : downOp ℚ α * A = A * downOp ℚ α + (r : Module.End ℚ (α → ℚ)) := by
    rw [hA, ← hcomm]
    noncomm_ring
  have hc : Commute (r : Module.End ℚ (α → ℚ)) A := Nat.cast_commute r A
  have hD : downOp ℚ α δ = 0 := downOp_single_bot h.finite_setOf_covBy
  have hstep : ∀ m : ℕ, (A ^ (m + 2)) δ ⊥ = (m + 1) * r * (A ^ m) δ ⊥ := by
    intro m
    rw [pow_succ', Module.End.mul_apply, hA, LinearMap.add_apply, Pi.add_apply,
      upOp_apply_bot, zero_add, ← hA, ← Module.End.mul_apply,
      mul_pow_succ_eq_of_mul_eq_add hc hda m, LinearMap.add_apply, Module.End.mul_apply, hD,
      map_zero, zero_add, LinearMap.smul_apply, Module.End.mul_apply, Module.End.natCast_apply]
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    push_cast
    ring
  have hφ : ∀ n : ℕ, (A ^ (2 * n)) δ ⊥ = ((2 * n - 1).doubleFactorial * r ^ n : ℕ) := by
    intro n
    induction n with
    | zero => simp [δ]
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, hstep, ih]
      rcases n with _ | n
      · simp
      · rw [show 2 * (n + 1) + 2 - 1 = (2 * (n + 1) - 1) + 2 by omega,
          Nat.doubleFactorial_add_two]
        push_cast
        rw [show ((2 * (n + 1) - 1 : ℕ) : ℚ) = 2 * n + 1 by
          push_cast [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
          ring]
        ring
  have hκ := upOp_add_downOp_pow_single_apply h.finite_setOf_covBy (⊥ : α) ⊥ (2 * n)
  rw [← hA, hφ] at hκ
  exact_mod_cast hκ.symm

/-- `DU - UD = r` in an `r`-differential poset, with `r` as a scalar operator. -/
theorem IsDifferential.downOp_mul_upOp_sub_eq_algebraMap (h : IsDifferential α r) :
    downOp ℚ α * upOp ℚ α - upOp ℚ α * downOp ℚ α =
      algebraMap ℚ (Module.End ℚ (α → ℚ)) (r : ℚ) := by
  rw [(isDifferential_iff_downOp_mul_upOp_sub r h.pos h.isGraded).1 h, map_natCast]

/-- Theorem 3.21.8: in an `r`-differential poset, `∑_{t ∈ P_n} e(t)² = rⁿ n!`. -/
@[enumerative_combinatorics "thm_3_21_8"]
theorem IsDifferential.finsum_numSatChains_sq_eq (h : IsDifferential α r) (n : ℕ) :
    ∑ᶠ t ∈ rankLevel α n, numSatChains α t ^ 2 = r ^ n * n.factorial := by
  classical
  have hL := h.finite_rankLevel n
  have key : ∀ m : ℕ, (((downOp ℚ α) ^ m * (upOp ℚ α) ^ m) (Pi.single ⊥ 1)) ⊥ =
      (r : ℚ) ^ m * m.factorial := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ (downOp ℚ α), mul_assoc,
        mul_pow_succ_of_commutator _ _ _ h.downOp_mul_upOp_sub_eq_algebraMap, mul_add,
        mul_smul_comm, LinearMap.add_apply, LinearMap.smul_apply,
        Module.End.mul_apply (downOp ℚ α ^ m) (upOp ℚ α ^ (m + 1) * downOp ℚ α),
        Module.End.mul_apply (upOp ℚ α ^ (m + 1)), downOp_single_bot h.finite_setOf_covBy,
        map_zero, map_zero, add_zero,
        Pi.smul_apply, ih, Nat.factorial_succ]
      push_cast
      ring
  apply Nat.cast_injective (R := ℚ)
  rw [finsum_mem_eq_finite_toFinset_sum _ hL]
  push_cast
  rw [← finsum_mem_eq_finite_toFinset_sum (fun t => (numSatChains α t : ℚ) ^ 2) hL,
    h.finsum_numSatChains_sq, ← Module.End.mul_apply, key]

/-- `D U^{j+1} P̄ = (j + 1) r U^j P̄ + U^{j+2} P̄ + r U^{j+1} P̄`. -/
theorem IsDifferential.downOp_upOp_pow_succ_one (h : IsDifferential α r) (j : ℕ) :
    downOp ℚ α ((upOp ℚ α ^ (j + 1)) 1) =
      ((j + 1 : ℚ) * r) • (upOp ℚ α ^ j) 1 + (upOp ℚ α ^ (j + 2)) 1 +
        (r : ℚ) • (upOp ℚ α ^ (j + 1)) 1 := by
  have := congrArg (fun T : Module.End ℚ (α → ℚ) => T 1)
    (mul_pow_succ_of_commutator _ _ _ h.downOp_mul_upOp_sub_eq_algebraMap j)
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at this
  rw [this, h.downOp_one, map_add, map_smul, ← Module.End.mul_apply, ← pow_succ]
  abel

/-- `(ax + bx²)' = a + 2bx`. -/
theorem derivative_smul_X_add_smul_X_sq (a b : ℚ) :
    d⁄dX ℚ (a • X + b • X ^ 2 : PowerSeries ℚ) = C a + C (2 * b) * X := by
  simp [smul_eq_C_mul, map_mul, map_ofNat]
  ring

/-- Theorem 3.21.9, (3.107): `e^{Dx} P̄ = e^{rx + rx²/2 + Ux} P̄`. -/
@[enumerative_combinatorics "thm_3_21_9a"]
theorem IsDifferential.seriesAction_expSeries_downOp (h : IsDifferential α r) :
    seriesAction (expSeries (downOp ℚ α)) 1 =
      seriesAction (PowerSeries.map (algebraMap ℚ (Module.End ℚ (α → ℚ)))
          ((exp ℚ).subst ((r : ℚ) • X + ((r : ℚ) / 2) • X ^ 2)) *
        expSeries (upOp ℚ α)) 1 := by
  have hf : constantCoeff ((r : ℚ) • X + ((r : ℚ) / 2) • X ^ 2 : PowerSeries ℚ) = 0 := by simp
  refine seriesAction_eq_of_succ_smul (downOp ℚ α) ?_ (succ_smul_coeff_expSeries_apply _ _)
    (succ_smul_coeff_map_mul_expSeries_apply _ _ _ _ (r : ℚ) (r : ℚ) ?_ ?_)
  · rw [coeff_mul_apply]
    simp [coeff_expSeries, constantCoeff_exp_subst _ hf]
  · rw [derivative_exp_subst _ hf, derivative_smul_X_add_smul_X_sq, mul_comm,
      show (2 : ℚ) * (r / 2) = r by ring]
  · intro j
    rcases j with _ | j
    · simp [coeff_expSeries, h.downOp_one, add_comm]
    · simp only [coeff_expSeries, LinearMap.smul_apply, map_smul, h.downOp_upOp_pow_succ_one,
        Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, smul_add, smul_smul]
      rw [Nat.factorial_succ (j + 1), Nat.factorial_succ j]
      match_scalars <;> field_simp

/-- Theorem 3.21.9, (3.108): `e^{(U + D)x} P̄ = e^{rx + rx² + 2Ux} P̄`. -/
@[enumerative_combinatorics "thm_3_21_9b"]
theorem IsDifferential.seriesAction_expSeries_upOp_add_downOp (h : IsDifferential α r) :
    seriesAction (expSeries (upOp ℚ α + downOp ℚ α)) 1 =
      seriesAction (PowerSeries.map (algebraMap ℚ (Module.End ℚ (α → ℚ)))
          ((exp ℚ).subst ((r : ℚ) • X + (r : ℚ) • X ^ 2)) *
        expSeries (2 • upOp ℚ α)) 1 := by
  have hf : constantCoeff ((r : ℚ) • X + (r : ℚ) • X ^ 2 : PowerSeries ℚ) = 0 := by simp
  have hU : ∀ n, upOp ℚ α ((upOp ℚ α ^ n) 1) = (upOp ℚ α ^ (n + 1)) 1 := fun n => by
    rw [pow_succ', Module.End.mul_apply]
  have h2 : ∀ n, (2 • upOp ℚ α) ^ n = ((2 : ℚ) ^ n) • upOp ℚ α ^ n := fun n => by
    rw [smul_pow, ← Nat.cast_smul_eq_nsmul ℚ]
    push_cast
    rfl
  refine seriesAction_eq_of_succ_smul (upOp ℚ α + downOp ℚ α) ?_
    (succ_smul_coeff_expSeries_apply _ _)
    (succ_smul_coeff_map_mul_expSeries_apply _ _ _ _ (2 * r : ℚ) (r : ℚ) ?_ ?_)
  · rw [coeff_mul_apply]
    simp [coeff_expSeries, constantCoeff_exp_subst _ hf]
  · rw [derivative_exp_subst _ hf, derivative_smul_X_add_smul_X_sq, mul_comm]
  · intro j
    rcases j with _ | j
    · simp only [nsmul_eq_mul, Nat.cast_ofNat, coeff_expSeries, Nat.factorial_zero, Nat.cast_one,
        inv_one, pow_zero, one_smul, Module.End.one_apply, LinearMap.add_apply, h.downOp_one,
        zero_add, Nat.factorial_one, pow_one, Module.End.mul_apply, Module.End.ofNat_apply,
        ↓reduceIte, smul_zero, add_zero]
      rw [two_mul]
      abel
    · simp only [coeff_expSeries, h2, LinearMap.smul_apply, LinearMap.add_apply, map_smul,
        hU, h.downOp_upOp_pow_succ_one, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false,
        smul_add, smul_smul]
      rw [Nat.factorial_succ (j + 1), Nat.factorial_succ j]
      match_scalars <;> field_simp <;> ring

/-- Theorem 3.21.9, (3.109): `e^{Dx} e^{Ux} P̄ = e^{rx + 3rx²/2 + 2Ux} P̄`. -/
@[enumerative_combinatorics "thm_3_21_9c"]
theorem IsDifferential.seriesAction_expSeries_downOp_mul_upOp (h : IsDifferential α r) :
    seriesAction (expSeries (downOp ℚ α) * expSeries (upOp ℚ α)) 1 =
      seriesAction (PowerSeries.map (algebraMap ℚ (Module.End ℚ (α → ℚ)))
          ((exp ℚ).subst ((r : ℚ) • X + (3 * (r : ℚ) / 2) • X ^ 2)) *
        expSeries (2 • upOp ℚ α)) 1 := by
  rw [expSeries_mul_expSeries_of_commutator _ _ _ h.downOp_mul_upOp_sub_eq_algebraMap,
    seriesAction_mul_congr _ h.seriesAction_expSeries_downOp]
  congr 1
  rw [mul_assoc, ← mul_assoc (expSeries _), ← map_algebraMap_mul_comm, mul_assoc,
    ← mul_assoc (PowerSeries.map _ _), ← map_mul,
    exp_subst_mul_exp_subst_eq_exp_subst_add (A := ℚ) (by simp) (by simp), expSeries_mul_self]
  congr 3
  module

omit [LocallyFiniteOrder α] in
/-- If `V f` never has a `0̂` coefficient, the `0̂` coefficient of `E · e^{Vx}` applied to `P̄`
is `E`. -/
theorem coeff_map_mul_expSeries_one_apply_bot (E : PowerSeries ℚ) (V : Module.End ℚ (α → ℚ))
    (hV : ∀ f, V f ⊥ = 0) (n : ℕ) :
    coeff n (PowerSeries.map (algebraMap ℚ (Module.End ℚ (α → ℚ))) E * expSeries V) 1 ⊥ =
      coeff n E := by
  rw [coeff_map_mul_expSeries_apply]
  have hW : (PowerSeries.mk fun j => coeff j (expSeries V) 1 ⊥) = 1 := by
    ext j
    rcases j with _ | j
    · simp [coeff_expSeries]
    · simp [coeff_expSeries, pow_succ', hV]
  rw [hW, mul_one]

omit [LocallyFiniteOrder α] in
/-- Along a chain `0̂ = c₀ ⋖ c₁ ⋖ ⋯` in a graded poset, `ρ(cᵢ) = i`. -/
theorem IsGraded.posetRank_chain_of_bot (hgr : IsGraded α) {n : ℕ} {c : Fin (n + 1) → α}
    (h0 : c 0 = ⊥) (hc : ∀ i : Fin n, c i.castSucc ⋖ c i.succ) (i : Fin (n + 1)) :
    posetRank (c i) = i := by
  induction i using Fin.induction with
  | zero => simp [h0]
  | succ i ih =>
    rw [hgr.posetRank_covBy (hc i), ih]
    simp

omit [LocallyFiniteOrder α] in
/-- `e(t)` counts the chains `0̂ = c₀ ⋖ ⋯ ⋖ cₙ = t`, `n = ρ(t)`. -/
theorem numSatChains_eq_card {t : α} {n : ℕ} (ht : posetRank t = n) :
    numSatChains α t = Nat.card {c : Fin (n + 1) → α //
      c 0 = ⊥ ∧ c (Fin.last n) = t ∧ ∀ i : Fin n, c i.castSucc ⋖ c i.succ} := by
  subst ht
  rfl

/-- In an `r`-differential poset the number of chains `0̂ = c₀ ⋖ ⋯ ⋖ cₙ` is `α(0 → n)`. -/
theorem IsDifferential.card_chains_from_bot (h : IsDifferential α r) (n : ℕ) :
    Nat.card {c : Fin (n + 1) → α // c 0 = ⊥ ∧ ∀ i : Fin n, c i.castSucc ⋖ c i.succ} =
      alphaZero α n := by
  have hrank := fun (c : {c : Fin (n + 1) → α //
      c 0 = ⊥ ∧ ∀ i : Fin n, c i.castSucc ⋖ c i.succ}) =>
    h.isGraded.posetRank_chain_of_bot c.2.1 c.2.2
  have : ∀ i, Finite (rankLevel α i) := fun i => (h.finite_rankLevel i).to_subtype
  have : Finite {c : Fin (n + 1) → α // c 0 = ⊥ ∧ ∀ i : Fin n, c i.castSucc ⋖ c i.succ} :=
    Finite.of_injective (fun c (i : Fin (n + 1)) => (⟨c.1 i, hrank c i⟩ : rankLevel α i))
      (fun c c' hcc' => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun hcc' i)))
  have : ∀ t : rankLevel α n, Finite {c : Fin (n + 1) → α //
      c 0 = ⊥ ∧ c (Fin.last n) = t ∧ ∀ i : Fin n, c i.castSucc ⋖ c i.succ} := fun t =>
    Finite.of_injective (fun c => (⟨c.1, c.2.1, c.2.2.2⟩ : {c : Fin (n + 1) → α //
      c 0 = ⊥ ∧ ∀ i : Fin n, c i.castSucc ⋖ c i.succ}))
      (fun c c' hcc' => Subtype.ext (Subtype.mk.inj hcc'))
  let := Fintype.ofFinite (rankLevel α n)
  let e : {c : Fin (n + 1) → α // c 0 = ⊥ ∧ ∀ i : Fin n, c i.castSucc ⋖ c i.succ} ≃
      Σ t : rankLevel α n, {c : Fin (n + 1) → α //
        c 0 = ⊥ ∧ c (Fin.last n) = t ∧ ∀ i : Fin n, c i.castSucc ⋖ c i.succ} :=
    { toFun := fun c => ⟨⟨c.1 (Fin.last n), by
          have := hrank c (Fin.last n)
          rw [Fin.val_last] at this
          exact this⟩,
        c.1, c.2.1, rfl, c.2.2⟩
      invFun := fun p => ⟨p.2.1, p.2.2.1, p.2.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Sigma.subtype_ext (Subtype.ext p.2.2.2.1) rfl }
  rw [Nat.card_congr e, Nat.card_sigma, alphaZero,
    ← finsum_subtype_eq_finsum_cond (fun t => t ∈ rankLevel α n), finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun t _ => (numSatChains_eq_card t.2).symm

/-- Theorem 3.21.10: `∑ₙ α(0 → n) xⁿ / n! = e^{rx + rx²/2}`. -/
@[enumerative_combinatorics "thm_3_21_10a"]
theorem IsDifferential.egf_alphaZero (h : IsDifferential α r) :
    PowerSeries.mk (fun n => (alphaZero α n : ℚ) / n.factorial) =
      (exp ℚ).subst ((r : ℚ) • X + ((r : ℚ) / 2) • X ^ 2) := by
  ext n
  have key := congrArg (coeff n) (congrFun h.seriesAction_expSeries_downOp ⊥)
  simp only [seriesAction, coeff_mk] at key
  rw [coeff_map_mul_expSeries_one_apply_bot _ _ upOp_apply_bot] at key
  rw [← key, coeff_mk, coeff_expSeries, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    downOp_pow_one_apply h.finite_setOf_covBy, h.card_chains_from_bot, div_eq_inv_mul]

/-- Theorem 3.21.10: `∑ₙ δₙ xⁿ / n! = e^{rx + rx²}`. -/
@[enumerative_combinatorics "thm_3_21_10b"]
theorem IsDifferential.egf_numHasseWalksFromBot (h : IsDifferential α r) :
    PowerSeries.mk (fun n => (numHasseWalksFromBot α n : ℚ) / n.factorial) =
      (exp ℚ).subst ((r : ℚ) • X + (r : ℚ) • X ^ 2) := by
  ext n
  have key := congrArg (coeff n) (congrFun h.seriesAction_expSeries_upOp_add_downOp ⊥)
  simp only [seriesAction, coeff_mk] at key
  rw [coeff_map_mul_expSeries_one_apply_bot _ _ (fun f => by simp [upOp_apply_bot])] at key
  rw [← key, coeff_mk, coeff_expSeries, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    upOp_add_downOp_pow_one_apply h.finite_setOf_covBy, numHasseWalksFromBot, div_eq_inv_mul]

omit [OrderBot α] [LocallyFiniteOrder α] in
/-- In a graded poset, the rank rises by one at each step of a chain of covers. -/
theorem IsGraded.posetRank_chain (hgr : IsGraded α) {k : ℕ} {c : Fin (k + 1) → α}
    (hc : ∀ i : Fin k, c i.castSucc ⋖ c i.succ) (i : Fin (k + 1)) :
    posetRank (c i) = posetRank (c 0) + i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [hgr.posetRank_covBy (hc i), ih]
    simp [add_assoc]

/-- In an `r`-differential poset there are finitely many elements of rank at most `M`. -/
theorem IsDifferential.finite_setOf_posetRank_le (h : IsDifferential α r) (M : ℕ) :
    {s : α | posetRank s ≤ M}.Finite := by
  have : {s : α | posetRank s ≤ M} = ⋃ m ∈ Finset.range (M + 1), rankLevel α m := by
    ext s
    simp [rankLevel]
  rw [this]
  exact Set.Finite.biUnion (Finset.finite_toSet _) fun m _ => h.finite_rankLevel m

/-- In an `r`-differential poset there are finitely many sequences of `k + 1` elements of rank at
most `M`. -/
theorem IsDifferential.finite_setOf_forall_posetRank_le (h : IsDifferential α r) (M k : ℕ) :
    {c : Fin (k + 1) → α | ∀ i, posetRank (c i) ≤ M}.Finite :=
  (Set.Finite.pi fun _ => h.finite_setOf_posetRank_le M).subset fun c hc => by
    simpa using hc

/-- `∑_{t ∈ Pₙ} (Dᵏ P̄)(t) = α(n → n + k)`. -/
theorem IsDifferential.sum_downOp_pow_one_apply (h : IsDifferential α r) (n k : ℕ) :
    ∑ t ∈ (h.finite_rankLevel n).toFinset, ((downOp ℚ α) ^ k) 1 t = upChainCount α n k := by
  classical
  simp_rw [downOp_pow_one_apply h.finite_setOf_covBy]
  rw [← Nat.cast_sum, sum_natCard_fiber (fun c : Fin (k + 1) → α => c 0)]
  · unfold upChainCount
    congr 1
    refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ?_)
    simp [rankLevel]
  · refine (h.finite_setOf_forall_posetRank_le (n + k) k).subset ?_
    rintro c ⟨hc0, hc⟩ i
    simp only [Set.Finite.mem_toFinset, rankLevel, Set.mem_ofPred_eq] at hc0
    rw [h.isGraded.posetRank_chain hc, hc0]
    omega

/-- `∑_{t ∈ Pₙ} (Uʲ P̄)(t) = α(n - j → n)` if `j ≤ n`, and `0` otherwise. -/
theorem IsDifferential.sum_upOp_pow_one_apply (h : IsDifferential α r) (n j : ℕ) :
    ∑ t ∈ (h.finite_rankLevel n).toFinset, ((upOp ℚ α) ^ j) 1 t =
      if j ≤ n then (upChainCount α (n - j) j : ℚ) else 0 := by
  classical
  simp_rw [upOp_pow_one_apply]
  rw [← Nat.cast_sum, sum_natCard_fiber (fun c : Fin (j + 1) → α => c (Fin.last j))]
  · have key : ∀ c : Fin (j + 1) → α, (∀ i : Fin j, c i.castSucc ⋖ c i.succ) →
        posetRank (c (Fin.last j)) = posetRank (c 0) + j := fun c hc => by
      rw [h.isGraded.posetRank_chain hc, Fin.val_last]
    split_ifs with hjn
    · unfold upChainCount
      congr 1
      refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ?_)
      simp only [Set.Finite.mem_toFinset, rankLevel, Set.mem_ofPred_eq]
      exact and_congr_left fun h2 => by
        rw [key c h2]
        omega
    · rw [Nat.cast_eq_zero, Nat.card_eq_zero]
      refine Or.inl ⟨fun ⟨c, h1, h2⟩ => hjn ?_⟩
      simp only [Set.Finite.mem_toFinset, rankLevel, Set.mem_ofPred_eq] at h1
      rw [key c h2] at h1
      omega
  · refine (h.finite_setOf_forall_posetRank_le n j).subset ?_
    rintro c ⟨hc0, hc⟩ i
    simp only [Set.Finite.mem_toFinset, rankLevel, Set.mem_ofPred_eq] at hc0
    have h1 := h.isGraded.posetRank_chain hc i
    have h2 := h.isGraded.posetRank_chain hc (Fin.last j)
    rw [Fin.val_last] at h2
    have := i.is_le
    omega

/-- The functional equation (3.111): `G(q, x) = e^{rx + rx²/2} G(q, qx)` for
`G(q, x) = ∑_{n, k} α(n → n + k) qⁿ xᵏ / k!`, as a series in `x` with coefficients in `ℚ⟦q⟧`. -/
@[enumerative_combinatorics "lem_3_21_p388_eq_3_111"]
theorem IsDifferential.upChainCount_functional_eq (h : IsDifferential α r) :
    PowerSeries.mk (fun k => PowerSeries.mk (fun n => (upChainCount α n k : ℚ) / k.factorial)) =
      PowerSeries.map (PowerSeries.C (R := ℚ))
          ((exp ℚ).subst ((r : ℚ) • X + ((r : ℚ) / 2) • X ^ 2)) *
        PowerSeries.rescale (PowerSeries.X : PowerSeries ℚ)
          (PowerSeries.mk fun k =>
            PowerSeries.mk (fun n => (upChainCount α n k : ℚ) / k.factorial)) := by
  set E : PowerSeries ℚ := (exp ℚ).subst ((r : ℚ) • X + ((r : ℚ) / 2) • X ^ 2) with hE
  have key (k : ℕ) (t : α) : ((downOp ℚ α) ^ k) 1 t / k.factorial =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        coeff p.1 E * (((upOp ℚ α) ^ p.2) 1 t / p.2.factorial) := by
    have := congrArg (fun F => coeff k (F t)) h.seriesAction_expSeries_downOp
    simp only [seriesAction, coeff_mk, expSeries, coeff_mul, coeff_map, LinearMap.sum_apply,
      Finset.sum_apply, Module.End.mul_apply, Module.algebraMap_end_apply, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul] at this
    rw [div_eq_inv_mul (((downOp ℚ α) ^ k) 1 t), this, hE]
    exact Finset.sum_congr rfl fun p _ => by rw [div_eq_inv_mul (((upOp ℚ α) ^ p.2) 1 t)]
  refine PowerSeries.ext fun k => PowerSeries.ext fun n => ?_
  rw [coeff_mk, coeff_mk, coeff_mul, map_sum]
  simp only [coeff_map, coeff_rescale, coeff_mk, coeff_C_mul, coeff_X_pow_mul']
  rw [← h.sum_downOp_pow_one_apply n k, Finset.sum_div, Finset.sum_congr rfl fun t _ => key k t,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_div, h.sum_upOp_pow_one_apply]
  split_ifs <;> simp

omit [OrderBot α] [LocallyFiniteOrder α] in
/-- `α(n → n) = #Pₙ`: a chain with no step is a single element. -/
theorem upChainCount_zero (n : ℕ) :
    upChainCount α n 0 = Nat.card {s : α // posetRank s = n} :=
  Nat.card_congr
    { toFun := fun c => ⟨c.1 0, c.2.1⟩
      invFun := fun s => ⟨fun _ => s.1, s.2, fun i => i.elim0⟩
      left_inv := fun c => Subtype.ext (funext fun i => by rw [Fin.fin_one_eq_zero i])
      right_inv := fun _ => rfl }

/-- Theorem 3.21.11: `∑_{n, k} α(n → n + k) qⁿ xᵏ / k! = F(P, q) exp(rx / (1 - q) +
rx² / (2 (1 - q²)))`, as a series in `x` with coefficients in `ℚ⟦q⟧`. -/
@[enumerative_combinatorics "thm_3_21_11"]
theorem IsDifferential.upChainCount_genFun (h : IsDifferential α r) :
    PowerSeries.mk (fun k => PowerSeries.mk (fun n => (upChainCount α n k : ℚ) / k.factorial)) =
      PowerSeries.C (rankGenSeries ℚ α) *
        (exp (PowerSeries ℚ)).subst
          (PowerSeries.C ((r : PowerSeries ℚ) * (1 - PowerSeries.X)⁻¹) * PowerSeries.X +
            PowerSeries.C ((r : PowerSeries ℚ) * (2 * (1 - PowerSeries.X ^ 2))⁻¹) *
              PowerSeries.X ^ 2) := by
  refine eq_of_eq_mul_rescale_X h.upChainCount_functional_eq
    (C_mul_exp_subst_eq_map_mul_rescale_X r _) ?_
  rw [coeff_mk, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_C,
    constantCoeff_exp_subst _ (by simp), mul_one]
  ext n
  simp [rankGenSeries, upChainCount_zero]

end EnumerativeCombinatorics
