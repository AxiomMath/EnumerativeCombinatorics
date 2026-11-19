/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# Rook numbers, rook polynomials and hit polynomials (Sections 2.3-2.4)

Elementary properties of rook numbers and rook polynomials used in Sections 2.3-2.4 of Stanley,
*Enumerative Combinatorics* Vol. 1: `r_0 = 1`, `r_1` is the number of squares, rook numbers are
the coefficients of the rook polynomial and are invariant under relabelling rows and columns,
empty columns of a Ferrers board do not change its rook numbers, and the falling factorials
`(x)_0, (x)_1, …` are linearly independent.

Theorem 2.3.1: for a board `B ⊆ [n] × [n]`, the hit polynomial is
`N_n(x) = ∑_k r_k (n - k)! (x - 1)^k` (2.22), and in particular `N_0 = ∑_k (-1)^k r_k (n - k)!`
(2.23). The proof writes `N_n(x) = ∑_w x ^ #(G_w ∩ B)`, where `G_w` is the graph of `w`, expands
`x ^ m = ∑_{T ⊆ [m]} (x - 1) ^ #T`, and exchanges the sums: a set `T` of squares lies in the
graph of a permutation only if it is nonattacking, and then it lies in exactly `(n - #T)!` of them.

## Main results

* `card_perm_extending`: a nonattacking set of `k` squares lies in the graphs of `(n - k)!`
  permutations of `[n]`.
* `hitPolynomial_eq_sum_rookNumber`: equation (2.22).
* `hitNumber_zero_eq_sum_rookNumber`: equation (2.23).

## References

* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 1][stanley2012], Theorem 2.3.1.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

section Rooks

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Every board admits exactly one placement of zero nonattacking rooks. -/
theorem rookNumber_zero (B : Finset (α × β)) : rookNumber B 0 = 1 := by
  rw [rookNumber, powersetCard_zero, filter_singleton, if_pos]
  · rfl
  · simp [IsNonattacking]

/-- The number of ways to place one rook on a board is its number of squares. -/
theorem rookNumber_one (B : Finset (α × β)) : rookNumber B 1 = #B := by
  rw [rookNumber, filter_true_of_mem, powersetCard_one, card_map]
  intro C hC
  obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hC).2
  simp [IsNonattacking]

/-- No `k` rooks can be placed on a board with fewer than `k` squares. -/
theorem rookNumber_eq_zero_of_card_lt {B : Finset (α × β)} {k : ℕ} (hk : #B < k) :
    rookNumber B k = 0 := by
  rw [rookNumber, powersetCard_eq_empty.mpr hk, filter_empty, card_empty]

/-- The coefficient of `x ^ k` in the rook polynomial of `B` is the rook number `r_k(B)`. -/
theorem coeff_rookPolynomial (B : Finset (α × β)) (k : ℕ) :
    (rookPolynomial B).coeff k = rookNumber B k := by
  simp only [rookPolynomial, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [rookNumber_eq_zero_of_card_lt (by simpa [Nat.lt_succ_iff] using hk)]
    simp

/-- Two boards have the same rook polynomial if and only if they have the same rook numbers. -/
theorem rookPolynomial_eq_rookPolynomial_iff {α' β' : Type*} [DecidableEq α'] [DecidableEq β']
    (B : Finset (α × β)) (B' : Finset (α' × β')) :
    rookPolynomial B = rookPolynomial B' ↔ ∀ k, rookNumber B k = rookNumber B' k := by
  refine ⟨fun h k => by simpa [coeff_rookPolynomial] using congrArg (coeff · k) h,
    fun h => ?_⟩
  ext k
  simp [coeff_rookPolynomial, h]

omit [DecidableEq α] [DecidableEq β] in
/-- Relabelling rows and columns injectively preserves being nonattacking. -/
theorem isNonattacking_map_iff {α' β' : Type*} (f : α ↪ α') (g : β ↪ β') (C : Finset (α × β)) :
    IsNonattacking (C.map (f.prodMap g)) ↔ IsNonattacking C := by
  constructor
  · intro h p hp q hq hpq
    simpa [f.injective.eq_iff, g.injective.eq_iff] using
      h _ (mem_map_of_mem _ hp) _ (mem_map_of_mem _ hq) ((f.prodMap g).injective.ne hpq)
  · rintro h _ hp' _ hq' hpq
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hp'
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hq'
    simpa [f.injective.eq_iff, g.injective.eq_iff] using h p hp q hq (fun e => hpq (e ▸ rfl))

/-- Relabelling rows and columns injectively does not change rook numbers. -/
theorem rookNumber_map {α' β' : Type*} [DecidableEq α'] [DecidableEq β'] (f : α ↪ α')
    (g : β ↪ β') (B : Finset (α × β)) (k : ℕ) :
    rookNumber (B.map (f.prodMap g)) k = rookNumber B k := by
  rw [rookNumber, rookNumber, powersetCard_map, filter_map, card_map]
  congr 1
  exact filter_congr fun C _ => isNonattacking_map_iff f g C

end Rooks

/-- The square `(x, y)` lies in the Ferrers board of shape `b` if and only if `1 ≤ x ≤ #b` and
`1 ≤ y ≤ b_x` (with `b` indexed from `1`). -/
theorem mk_mem_ferrersBoard_iff {b : List ℕ} {x y : ℕ} :
    (x, y) ∈ ferrersBoard b ↔ 1 ≤ x ∧ x ≤ b.length ∧ 1 ≤ y ∧ y ≤ b.getD (x - 1) 0 := by
  simp only [ferrersBoard, mem_biUnion, mem_range, mem_image, mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, hj, rfl, rfl⟩
    simp only [Nat.add_sub_cancel]
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨x - 1, by omega, y, ⟨h3, h4⟩, by omega, rfl⟩

/-- The Ferrers board of shape `(a, c_1, …, c_m)` is its first column together with the Ferrers
board of shape `(c_1, …, c_m)` shifted one column to the right. -/
theorem ferrersBoard_cons (a : ℕ) (c : List ℕ) :
    ferrersBoard (a :: c) = (Icc 1 a).image (fun j => (1, j)) ∪
      (ferrersBoard c).map ((addLeftEmbedding 1).prodMap (Function.Embedding.refl ℕ)) := by
  ext ⟨x, y⟩
  simp only [mk_mem_ferrersBoard_iff, mem_union, mem_image, mem_Icc, Prod.mk.injEq, mem_map,
    Function.Embedding.coe_prodMap, Prod.exists, Prod.map_apply, addLeftEmbedding_apply,
    Function.Embedding.refl_apply, List.length_cons]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases x with _ | _ | x
    · omega
    · exact Or.inl ⟨y, ⟨h3, by simpa using h4⟩, rfl, rfl⟩
    · exact Or.inr ⟨x + 1, y, ⟨by omega, by omega, h3, by simpa using h4⟩, by omega, rfl⟩
  · rintro (⟨j, ⟨hj1, hj2⟩, rfl, rfl⟩ | ⟨u, v, ⟨h1, h2, h3, h4⟩, rfl, rfl⟩)
    · simp [hj1, hj2]
    · refine ⟨by omega, by omega, h3, ?_⟩
      obtain ⟨u, rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
      simpa [Nat.add_comm 1] using h4

/-- The Ferrers board of shape `b` has `b.sum` squares. -/
theorem card_ferrersBoard (b : List ℕ) : #(ferrersBoard b) = b.sum := by
  induction b with
  | nil => rfl
  | cons a c ih =>
    rw [ferrersBoard_cons, card_union_of_disjoint, card_map, ih,
      card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Nat.card_Icc,
      List.sum_cons]
    · omega
    · rw [disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [mem_image, Prod.mk.injEq] at h1
      obtain ⟨_, _, rfl, rfl⟩ := h1
      simp only [mem_map, Function.Embedding.coe_prodMap, Prod.exists, Prod.map_apply,
        addLeftEmbedding_apply, Function.Embedding.refl_apply, Prod.mk.injEq] at h2
      obtain ⟨u, v, hu, h, rfl⟩ := h2
      have := (mk_mem_ferrersBoard_iff.mp hu).1
      omega

/-- A Ferrers board has at most as many nonattacking rooks as columns. -/
theorem rookNumber_ferrersBoard_eq_zero {b : List ℕ} {k : ℕ} (hk : b.length < k) :
    rookNumber (ferrersBoard b) k = 0 := by
  rw [rookNumber, card_eq_zero, filter_eq_empty_iff]
  intro C hC hna
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hC
  have : #C ≤ #(Icc 1 b.length) := by
    refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq hpq => ?_)
    · obtain ⟨x, y⟩ := p
      have := mk_mem_ferrersBoard_iff.mp (hsub hp)
      simp only [coe_Icc, Set.mem_Icc]
      omega
    · by_contra hne
      exact (hna p hp q hq hne).1 hpq
  simp only [Nat.card_Icc] at this
  omega

/-- The Ferrers board of shape `(0, c_1, …, c_m)` is the Ferrers board of shape
`(c_1, …, c_m)` shifted one column to the right. -/
theorem ferrersBoard_cons_zero (c : List ℕ) :
    ferrersBoard (0 :: c) =
      (ferrersBoard c).map ((addLeftEmbedding 1).prodMap (Function.Embedding.refl ℕ)) := by
  simp [ferrersBoard_cons]

/-- Initial empty columns do not change the rook numbers of a Ferrers board. -/
theorem rookNumber_ferrersBoard_replicate_zero_append (p : ℕ) (c : List ℕ) (k : ℕ) :
    rookNumber (ferrersBoard (List.replicate p 0 ++ c)) k = rookNumber (ferrersBoard c) k := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [List.replicate_succ, List.cons_append, ferrersBoard_cons_zero, rookNumber_map, ih]

/-- Initial empty columns do not change the rook polynomial of a Ferrers board. -/
theorem rookPolynomial_ferrersBoard_replicate_zero_append (p : ℕ) (c : List ℕ) :
    rookPolynomial (ferrersBoard (List.replicate p 0 ++ c)) = rookPolynomial (ferrersBoard c) :=
  (rookPolynomial_eq_rookPolynomial_iff _ _).mpr
    (rookNumber_ferrersBoard_replicate_zero_append p c)

/-- The falling factorials `(x)_0, (x)_1, …, (x)_{n-1}` are linearly independent over `ℤ`. -/
theorem eq_zero_of_sum_C_mul_descPochhammer_eq_zero {n : ℕ} {e : ℕ → ℤ}
    (h : ∑ j ∈ range n, C (e j) * descPochhammer ℤ j = 0) : ∀ j < n, e j = 0 := by
  have hli := (Polynomial.Sequence.mk (fun n => descPochhammer ℤ n) (fun n => by
    rw [degree_eq_natDegree (monic_descPochhammer ℤ n).ne_zero,
      descPochhammer_natDegree])).linearIndependent
  intro j hj
  exact linearIndependent_iff'.mp hli (range n) e (by simpa [C_mul'] using h) j (mem_range.mpr hj)

/-- The falling factorials `(x)_m, (x)_{m-1}, …, (x)_0` are linearly independent over `ℤ`. -/
theorem eq_of_sum_C_mul_descPochhammer_eq {m : ℕ} {a b : ℕ → ℤ}
    (h : ∑ k ∈ range (m + 1), C (a k) * descPochhammer ℤ (m - k) =
      ∑ k ∈ range (m + 1), C (b k) * descPochhammer ℤ (m - k)) :
    ∀ k ≤ m, a k = b k := by
  have h' : ∑ j ∈ range (m + 1), C (a (m - j) - b (m - j)) * descPochhammer ℤ j = 0 := by
    rw [← sum_range_reflect]
    have : ∑ j ∈ range (m + 1), C (a (m - (m + 1 - 1 - j)) - b (m - (m + 1 - 1 - j))) *
        descPochhammer ℤ (m + 1 - 1 - j) =
        ∑ k ∈ range (m + 1), (C (a k) * descPochhammer ℤ (m - k) -
          C (b k) * descPochhammer ℤ (m - k)) := by
      refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.mp hj
      rw [show m - (m + 1 - 1 - j) = j by omega, show m + 1 - 1 - j = m - j by omega, C_sub,
        sub_mul]
    rw [this, sum_sub_distrib, h, sub_self]
  intro k hk
  have := eq_zero_of_sum_C_mul_descPochhammer_eq_zero h' (m - k) (by omega)
  rw [show m - (m - k) = k by omega] at this
  omega

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset Polynomial

variable {n : ℕ} (B : Finset (Fin n × Fin n))

/-- The squares of a nonattacking set lie in distinct columns. -/
theorem IsNonattacking.injOn_fst {α β : Type*}
    {C : Finset (α × β)} (hC : IsNonattacking C) : Set.InjOn Prod.fst (C : Set (α × β)) :=
  fun p hp q hq h => by_contra fun hne => (hC p hp q hq hne).1 h

/-- The squares of a nonattacking set lie in distinct rows. -/
theorem IsNonattacking.injOn_snd {α β : Type*}
    {C : Finset (α × β)} (hC : IsNonattacking C) : Set.InjOn Prod.snd (C : Set (α × β)) :=
  fun p hp q hq h => by_contra fun hne => (hC p hp q hq hne).2 h

/-- A nonattacking set of squares of `[n] × [n]` has at most `n` squares. -/
theorem IsNonattacking.card_le {C : Finset (Fin n × Fin n)} (hC : IsNonattacking C) : #C ≤ n := by
  simpa using card_le_card_of_injOn (t := (univ : Finset (Fin n))) Prod.fst
    (fun _ _ => mem_coe.2 (mem_univ _)) hC.injOn_fst

/-- If `C` is not nonattacking, then no permutation of `[n]` has a graph containing `C`. -/
theorem card_perm_extending_of_not_isNonattacking {C : Finset (Fin n × Fin n)}
    (hC : ¬ IsNonattacking C) : #{w : Equiv.Perm (Fin n) | ∀ p ∈ C, w p.1 = p.2} = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro w _ hw
  refine hC fun p hp q hq hne => ⟨fun h => hne (Prod.ext h ?_), fun h => hne (Prod.ext ?_ h)⟩
  · rw [← hw p hp, ← hw q hq, h]
  · exact w.injective (by rw [hw p hp, hw q hq, h])

/-- A nonattacking set `C` of `k` squares of `[n] × [n]` is contained in the graph of exactly
`(n - k)!` permutations. -/
theorem card_perm_extending {C : Finset (Fin n × Fin n)} (hC : IsNonattacking C) :
    #{w : Equiv.Perm (Fin n) | ∀ p ∈ C, w p.1 = p.2} = (n - #C).factorial := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun p : C => p.1.1) (fun p : C => p.1.2)
    (fun p q h => Subtype.ext (hC.injOn_fst p.2 q.2 h))
    (fun p q h => Subtype.ext (hC.injOn_snd p.2 q.2 h))
  set A := C.image Prod.fst
  have hA : #A = #C := card_image_of_injOn hC.injOn_fst
  have e : {w : Equiv.Perm (Fin n) // ∀ p ∈ C, w p.1 = p.2} ≃
      {f : Equiv.Perm (Fin n) // ∀ a, ¬ (a ∉ A) → f a = a} :=
    { toFun := fun w => ⟨σ⁻¹ * w.1, fun a ha => by
        obtain ⟨p, hp, rfl⟩ := mem_image.1 (not_not.1 ha)
        have := hσ ⟨p, hp⟩
        simp only at this
        simp [w.2 p hp, ← this]⟩
      invFun := fun f => ⟨σ * f.1, fun p hp => by
        have := hσ ⟨p, hp⟩
        simp only at this
        simp [f.2 p.1 (not_not.2 (mem_image_of_mem _ hp)), this]⟩
      left_inv := fun w => by ext; simp
      right_inv := fun f => by ext; simp }
  rw [← Fintype.card_subtype, Fintype.card_congr e,
    ← Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm _), Fintype.card_perm, ← hA]
  congr 1
  simp [Fintype.card_subtype, filter_not, card_sdiff]

/-- The hit polynomial is `∑_w x ^ #(G_w ∩ B)`, where `G_w` is the graph of `w`. -/
theorem hitPolynomial_eq_sum_pow_card :
    hitPolynomial B = ∑ w : Equiv.Perm (Fin n), (X : ℤ[X]) ^ #{p ∈ B | w p.1 = p.2} := by
  have hS : ∀ w : Equiv.Perm (Fin n), #{p ∈ B | w p.1 = p.2} ≤ n := fun w => by
    simpa using card_le_card_of_injOn (t := (univ : Finset (Fin n))) Prod.fst
      (fun _ _ => mem_coe.2 (mem_univ _)) fun p hp q hq h => by
        simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
        exact Prod.ext h (by rw [← hp.2, ← hq.2, h])
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (n + 1))
    (g := fun w => #{p ∈ B | w p.1 = p.2}) (fun w _ => mem_range.2 (Nat.lt_succ_of_le (hS w)))]
  unfold hitPolynomial hitNumber
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl (fun w hw => by rw [(mem_filter.1 hw).2]), sum_const, nsmul_eq_mul]
  simp

/-- Summing over the subsets `T ⊆ B`, weighted by the number of permutations whose graph contains
`T`, only the nonattacking `T` contribute, each with weight `(n - #T)!`. -/
theorem sum_powerset_card_perm_extending_smul {R : Type*} [Semiring R] (x : R) :
    ∑ T ∈ B.powerset, #{w : Equiv.Perm (Fin n) | ∀ p ∈ T, w p.1 = p.2} • x ^ #T =
      ∑ T ∈ B.powerset with IsNonattacking T, (n - #T).factorial • x ^ #T := by
  rw [sum_filter]
  refine sum_congr rfl fun T _ => ?_
  split_ifs with hT
  · rw [card_perm_extending hT]
  · rw [card_perm_extending_of_not_isNonattacking hT, zero_smul]

/-- Theorem 2.3.1, equation (2.22): `N_n(x) = ∑_{k=0}^n r_k (n - k)! (x - 1)^k`. -/
@[enumerative_combinatorics "thm_2_3_1a"]
theorem hitPolynomial_eq_sum_rookNumber :
    hitPolynomial B =
      ∑ k ∈ range (n + 1), C ((rookNumber B k * (n - k).factorial : ℕ) : ℤ) * (X - 1) ^ k := by
  have h2 : ∀ w : Equiv.Perm (Fin n), (X : ℤ[X]) ^ #{p ∈ B | w p.1 = p.2} =
      ∑ T ∈ ({p ∈ B | w p.1 = p.2} : Finset _).powerset, (X - 1) ^ #T := fun w => by
    have := sum_pow_mul_eq_add_pow (X - 1 : ℤ[X]) 1 {p ∈ B | w p.1 = p.2}
    simp only [one_pow, mul_one, sub_add_cancel] at this
    exact this.symm
  have h3 : ∑ w : Equiv.Perm (Fin n), ∑ T ∈ ({p ∈ B | w p.1 = p.2} : Finset _).powerset,
        ((X : ℤ[X]) - 1) ^ #T =
      ∑ T ∈ B.powerset, ∑ w ∈ {w : Equiv.Perm (Fin n) | ∀ p ∈ T, w p.1 = p.2},
        ((X : ℤ[X]) - 1) ^ #T := by
    refine sum_comm' fun w T => ?_
    simp only [mem_univ, true_and, mem_powerset, mem_filter, subset_iff]
    exact ⟨fun h => ⟨fun p hp => (h hp).2, fun p hp => (h hp).1⟩,
      fun h p hp => ⟨h.2 hp, h.1 p hp⟩⟩
  rw [hitPolynomial_eq_sum_pow_card, sum_congr rfl fun w _ => h2 w, h3]
  simp_rw [sum_const]
  rw [sum_powerset_card_perm_extending_smul, ← sum_fiberwise_of_maps_to (t := range (n + 1))
    (g := card) (fun T hTm => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hTm).2.card_le))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr rfl (fun T hT => by rw [(mem_filter.1 hT).2]), sum_const, smul_smul]
  have : #{T ∈ {T ∈ B.powerset | IsNonattacking T} | #T = k} = rookNumber B k := by
    rw [rookNumber, powersetCard_eq_filter, filter_filter, filter_filter]
    simp_rw [and_comm]
  rw [this, nsmul_eq_mul]
  simp

/-- Theorem 2.3.1, equation (2.23): `N_0 = N_n(0) = ∑_{k=0}^n (-1)^k r_k (n - k)!`. -/
@[enumerative_combinatorics "thm_2_3_1b"]
theorem hitNumber_zero_eq_sum_rookNumber :
    (hitNumber B 0 : ℤ) =
      ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * ((rookNumber B k * (n - k).factorial : ℕ) : ℤ) := by
  have h := congrArg (eval 0) (hitPolynomial_eq_sum_rookNumber B)
  simp only [hitPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub,
    eval_one, zero_sub] at h
  rw [sum_eq_single 0 (fun j _ hj => by simp [zero_pow hj]) (by simp)] at h
  simpa [mul_comm] using h

end EnumerativeCombinatorics
