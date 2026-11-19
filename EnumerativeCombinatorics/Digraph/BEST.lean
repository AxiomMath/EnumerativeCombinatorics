/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Digraph.Basic
public import EnumerativeCombinatorics.Digraph.EulerianTourExitOrder
public import EnumerativeCombinatorics.Digraph.LastExitTree

/-!
# The BEST theorem

## The number of exit orderings compatible with an oriented tree (Section 5.6)

For an oriented spanning subtree `T` of a finite digraph `D` with root `init e`, the set
`Ω(D, e, T)` of exit orderings has `∏_u (outdeg u - 1)!` elements (proof of Theorem 5.6.2 of
Stanley, *Enumerative Combinatorics* Vol. 2, p. 57). Every vertex `u ≠ init e` is the initial
vertex of exactly one edge of `T`, so each `σ_u` is an ordering of the edges leaving `u` with a
prescribed last entry (or, at `u = init e`, a prescribed first entry `e`).

## Rotating tours (Section 5.6)

A tour, and an Eulerian tour, stays one when it is rotated (proof of Corollary 5.6.3 of Stanley,
*Enumerative Combinatorics* Vol. 2, p. 57); consequently the number `ε(D, e)` of Eulerian tours
beginning with `e` does not depend on `e`.

## Eulerian tours and oriented trees: the BEST theorem (Section 5.6)

The BEST theorem (Theorem 5.6.2 of Stanley, *Enumerative Combinatorics* Vol. 2): for a connected
balanced digraph `D` and an edge `e` with `v = init e`, the number `ε(D, e)` of Eulerian tours
beginning with `e` is `τ(D, v) ∏_u (outdeg u - 1)!`, from the count of the tours with a given
last-exit tree. Its steps are proved in the files it imports: the last exits of an Eulerian tour
form an oriented spanning subtree and determine the exit orders (`BESTLastExit`), the number of
exit orderings compatible with a tree (`BESTExitOrderings`), the injectivity of the exit orders,
the in/out count along a trail and the greedy construction of a tour from exit orderings
(`BESTGreedy`), and the rotation of Eulerian tours with the independence of `ε(D, e)` from `e`
(`BESTRotate`). Then Corollary 5.6.3: `τ(D, v)` does not depend on `v`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

namespace FinDigraph

variable {V E : Type*} (D : FinDigraph V E)

/-- In an oriented spanning subtree with root `v`, every vertex `u ≠ v` is the initial vertex of
exactly one edge of the tree. -/
private lemma IsOrientedTree.existsUnique_init {T : Finset E} {v : V}
    (hT : D.IsOrientedTree T v) {u : V} (hu : u ≠ v) : ∃! f, f ∈ T ∧ D.init f = u := by
  obtain ⟨⟨n, γ⟩, ⟨⟨x, h0, hl, hs⟩, hmem⟩, -⟩ := hT u
  obtain _ | m := n
  · exact absurd (h0.symm.trans hl) hu
  refine ⟨γ 0, ⟨hmem 0, (hs 0).1.trans h0⟩, ?_⟩
  have key : ∀ f, f ∈ T → D.init f = u →
      ∃ p : Σ n, Fin n → E, (D.IsWalk u v p.2 ∧ ∀ i, p.2 i ∈ T) ∧
        ∃ h : 0 < p.1, p.2 ⟨0, h⟩ = f := by
    intro f hfT hfu
    obtain ⟨⟨k, δ⟩, ⟨hδ, hδT⟩, -⟩ := hT (D.fin f)
    refine ⟨⟨k + 1, Fin.cons f δ⟩, ⟨(D.isWalk_cons_iff _ _ _ _).2 ⟨hfu, hδ⟩, fun i => ?_⟩,
      Nat.succ_pos _, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hfT
    · simpa using hδT j
  intro g ⟨hgT, hgu⟩
  obtain ⟨p, hp, hpos, hpg⟩ := key g hgT hgu
  obtain ⟨q, -, huniq⟩ := hT u
  obtain rfl : p = ⟨m + 1, γ⟩ := (huniq p hp).trans (huniq _ ⟨⟨x, h0, hl, hs⟩, hmem⟩).symm
  exact hpg.symm

/-- The orderings of a finset `S` ending with `t`. -/
private noncomputable def lastPerms [DecidableEq E] (S : Finset E) (t : E) : Finset (List E) :=
  (((S.erase t).toList.permutations).map (· ++ [t])).toFinset

/-- The orderings of a finset `S` beginning with `t`. -/
private noncomputable def headPerms [DecidableEq E] (S : Finset E) (t : E) : Finset (List E) :=
  (((S.erase t).toList.permutations).map (t :: ·)).toFinset

private lemma perm_toList_erase [DecidableEq E] {S : Finset E} {t : E} {l : List E}
    (hl : l.Nodup) (htl : t ∉ l) (hS : ∀ f, f ∈ l ∨ f = t ↔ f ∈ S) :
    l.Perm (S.erase t).toList := by
  refine (List.perm_ext_iff_of_nodup hl (Finset.nodup_toList _)).2 fun f => ?_
  rw [Finset.mem_toList, Finset.mem_erase, ← hS f]
  exact ⟨fun hf => ⟨fun h => htl (h ▸ hf), Or.inl hf⟩, fun ⟨hft, hf⟩ => hf.resolve_right hft⟩

private lemma mem_or_eq_iff_of_perm_toList_erase [DecidableEq E] {S : Finset E} {t : E}
    {l : List E} (ht : t ∈ S) (hl : l.Perm (S.erase t).toList) (f : E) :
    f ∈ l ∨ f = t ↔ f ∈ S := by
  rw [hl.mem_iff, Finset.mem_toList, Finset.mem_erase]
  grind

private lemma mem_lastPerms_iff [DecidableEq E] {S : Finset E} {t : E} (ht : t ∈ S)
    (l : List E) :
    l ∈ lastPerms S t ↔ l.Nodup ∧ (∀ f, f ∈ l ↔ f ∈ S) ∧ l.getLast? = some t := by
  simp only [lastPerms, List.mem_toFinset, List.mem_map, List.mem_permutations]
  constructor
  · rintro ⟨l', hl', rfl⟩
    have htl : t ∉ l' := fun h => by simpa using hl'.subset h
    refine ⟨?_, fun f => ?_, by simp⟩
    · simpa [List.nodup_append, hl'.nodup_iff.2 (Finset.nodup_toList _)] using
        fun a (ha : a ∈ l') (h : a = t) => htl (h ▸ ha)
    · simpa using mem_or_eq_iff_of_perm_toList_erase ht hl' f
  · rintro ⟨hnd, hmem, hlast⟩
    obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.1 hlast
    rw [List.nodup_append] at hnd
    have htl : t ∉ l' := fun h => hnd.2.2 _ h _ (List.mem_singleton_self t) rfl
    refine ⟨l', perm_toList_erase hnd.1 htl fun f => ?_, rfl⟩
    simpa using hmem f

private lemma mem_headPerms_iff [DecidableEq E] {S : Finset E} {t : E} (ht : t ∈ S)
    (l : List E) :
    l ∈ headPerms S t ↔ l.Nodup ∧ (∀ f, f ∈ l ↔ f ∈ S) ∧ l.head? = some t := by
  simp only [headPerms, List.mem_toFinset, List.mem_map, List.mem_permutations]
  constructor
  · rintro ⟨l', hl', rfl⟩
    have htl : t ∉ l' := fun h => by simpa using hl'.subset h
    refine ⟨List.nodup_cons.2 ⟨htl, hl'.nodup_iff.2 (Finset.nodup_toList _)⟩, fun f => ?_, rfl⟩
    simpa [or_comm] using mem_or_eq_iff_of_perm_toList_erase ht hl' f
  · rintro ⟨hnd, hmem, hhead⟩
    obtain ⟨l', rfl⟩ := List.head?_eq_some_iff.1 hhead
    rw [List.nodup_cons] at hnd
    refine ⟨l', perm_toList_erase hnd.2 hnd.1 fun f => ?_, rfl⟩
    simpa [or_comm] using hmem f

/-- The number of exit orderings compatible with an oriented tree (proof of Theorem 5.6.2,
p. 57): if `T` is an oriented spanning subtree of `D` with root `init e`, then
`#Ω(D, e, T) = ∏_u (outdeg u - 1)!`. -/
@[enumerative_combinatorics "lem_5_6_p57_card_exit_orderings"]
theorem ncard_exitOrderings [Fintype V] [Fintype E] {e : E} {T : Finset E}
    (hT : D.IsOrientedTree T (D.init e)) :
    (D.exitOrderings e T).ncard = ∏ u, (D.outdeg u - 1).factorial := by
  classical
  have hex : ∀ u, ∃ t, D.init t = u ∧ (u = D.init e → t = e) ∧
      (u ≠ D.init e → t ∈ T ∧ ∀ f, f ∈ T → D.init f = u → f = t) := by
    intro u
    by_cases hu : u = D.init e
    · exact ⟨e, hu.symm, fun _ => rfl, fun h => absurd hu h⟩
    · obtain ⟨t, ⟨htT, htu⟩, huniq⟩ := hT.existsUnique_init D hu
      exact ⟨t, htu, fun h => absurd h hu, fun _ => ⟨htT, fun f hf hfu => huniq f ⟨hf, hfu⟩⟩⟩
  choose t htu hte htT using hex
  let S : V → Finset E := fun u => univ.filter fun f => D.init f = u
  have htS : ∀ u, t u ∈ S u := fun u => by simp [S, htu]
  let F : V → Finset (List E) := fun u =>
    if u = D.init e then headPerms (S u) (t u) else lastPerms (S u) (t u)
  have hF : D.exitOrderings e T = ↑(Fintype.piFinset F) := by
    ext σ
    simp only [exitOrderings, Set.mem_ofPred_eq, Fintype.coe_piFinset, Set.mem_pi,
      Set.mem_univ, Finset.mem_coe, true_implies]
    refine forall_congr' fun u => ?_
    have hS : ∀ f, f ∈ S u ↔ D.init f = u := fun f => by simp [S]
    by_cases hu : u = D.init e
    · subst hu
      rw [show F (D.init e) = headPerms (S (D.init e)) (t (D.init e)) from if_pos rfl,
        mem_headPerms_iff (htS _), hte _ rfl]
      simp only [hS, ne_eq, not_true_eq_false, false_implies, and_true, true_implies]
    · simp only [F, hu, if_false, mem_lastPerms_iff (htS _), hS, false_implies, true_and,
        ne_eq, not_false_eq_true, true_implies]
      refine and_congr_right fun _ => and_congr_right fun hmem =>
        ⟨?_, fun h => ⟨t u, (htT u hu).1, h⟩⟩
      rintro ⟨f, hfT, hf⟩
      rw [hf, (htT u hu).2 f hfT ((hmem f).1 (List.mem_of_getLast? hf))]
  rw [hF, Set.ncard_coe_finset, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [show D.outdeg u = #(S u) by simp only [outdeg, S]]
  simp only [F]
  split_ifs
  · rw [headPerms, List.toFinset_card_of_nodup
      ((List.nodup_permutations _ (Finset.nodup_toList _)).map (List.cons_injective)),
      List.length_map, List.length_permutations, Finset.length_toList,
      Finset.card_erase_of_mem (htS _)]
  · rw [lastPerms, List.toFinset_card_of_nodup
      ((List.nodup_permutations _ (Finset.nodup_toList _)).map (List.append_left_injective [t u])),
      List.length_map, List.length_permutations, Finset.length_toList,
      Finset.card_erase_of_mem (htS _)]

end FinDigraph

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

namespace FinDigraph

variable {V E : Type*} (D : FinDigraph V E)

/-- A nonempty list `a :: t` is a tour iff it is duplicate-free and the cyclic chain
`a :: t ++ [a]` holds. -/
private theorem isTour_cons_iff (a : E) (t : List E) :
    D.IsTour (a :: t) ↔
      (a :: t).Nodup ∧ (a :: t ++ [a]).IsChain (fun x y => D.fin x = D.init y) := by
  simp only [IsTour, List.isChain_append, List.getLast?_eq_some_getLast (List.cons_ne_nil a t),
    Option.mem_def, Option.some.injEq, List.head?_cons, forall_eq', List.isChain_singleton,
    true_and, List.head_cons]
  exact ⟨fun ⟨_, h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨List.cons_ne_nil a t, h₁, h₂, h₃⟩⟩

private theorem isTour_append_singleton {a : E} {t : List E} (h : D.IsTour (a :: t)) :
    D.IsTour (t ++ [a]) := by
  rcases t with _ | ⟨b, s⟩
  · exact h
  rw [isTour_cons_iff] at h
  rw [List.cons_append, isTour_cons_iff]
  obtain ⟨hn, hc⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← List.cons_append]
    exact (List.perm_append_singleton a (b :: s)).nodup_iff.mpr hn
  · rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at hc
    rw [List.isChain_append]
    refine ⟨hc.2, List.isChain_singleton _, ?_⟩
    intro x hx y hy
    rw [← List.cons_append, List.getLast?_concat, Option.mem_def, Option.some.injEq] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hx hy
    exact hc.1

private theorem IsTour.rotate {l : List E} (h : D.IsTour l) (i : ℕ) : D.IsTour (l.rotate i) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [← List.rotate_rotate]
    rcases hl : l.rotate i with _ | ⟨a, t⟩
    · rw [hl] at ih
      exact absurd ih (fun ⟨h, _⟩ => h rfl)
    · rw [hl] at ih
      rw [List.rotate_cons_succ, List.rotate_zero]
      exact D.isTour_append_singleton ih

/-- A tour stays a tour under rotation: `IsTour (l.rotate i) ↔ IsTour l`. -/
theorem isTour_rotate_iff (l : List E) (i : ℕ) :
    D.IsTour (l.rotate i) ↔ D.IsTour l := by
  refine ⟨fun h => ?_, fun h => IsTour.rotate D h i⟩
  have := IsTour.rotate D h (l.length * i - i)
  rwa [List.rotate_rotate, Nat.add_sub_cancel' ?_, List.rotate_length_mul] at this
  rcases l with _ | ⟨a, t⟩
  · exact absurd h (fun ⟨h, _⟩ => h rfl)
  · exact Nat.le_mul_of_pos_left i (List.length_pos_of_ne_nil (List.cons_ne_nil a t))

/-- Rotating an Eulerian tour (proof of Corollary 5.6.3, p. 57): `e₁ ⋯ e_q` is an Eulerian tour
if and only if `eᵢ ⋯ e_q e₁ ⋯ eᵢ₋₁` is. Stated for the rotation `l.rotate i` by any number `i`
of places (the book's `i - 1`, which Mathlib takes modulo the length). -/
@[enumerative_combinatorics "lem_5_6_p57_rotate_tour"]
theorem isEulerianTour_rotate_iff (l : List E) (i : ℕ) :
    D.IsEulerianTour (l.rotate i) ↔ D.IsEulerianTour l := by
  simp only [IsEulerianTour, isTour_rotate_iff, List.mem_rotate]

/-- A duplicate-free list is the only rotation of itself with the same head. -/
private theorem eq_of_isRotated_of_head?_eq {l l' : List E} (hn : l.Nodup) (hr : l ~r l')
    (hh : l.head? = l'.head?) : l = l' := by
  obtain ⟨k, rfl⟩ := hr
  rcases l with _ | ⟨a, t⟩
  · simp
  have hpos : 0 < (a :: t).length := by simp
  rw [← List.rotate_mod] at hh ⊢
  rw [List.head?_rotate (Nat.mod_lt _ hpos)] at hh
  have hk : k % (a :: t).length = 0 := by
    have h0 : (a :: t)[0]? = (a :: t)[k % (a :: t).length]? := by simpa using hh
    rw [List.getElem?_eq_getElem hpos, List.getElem?_eq_getElem (Nat.mod_lt _ hpos),
      Option.some.injEq] at h0
    exact ((hn.getElem_inj_iff).mp h0).symm
  rw [hk, List.rotate_zero]

/-- Rotating an Eulerian tour so that it begins with a given edge. -/
private theorem head?_rotate_idxOf [DecidableEq E] {l : List E} {e : E} (he : e ∈ l) :
    (l.rotate (l.idxOf e)).head? = some e := by
  rw [List.head?_rotate (List.idxOf_lt_length_of_mem he), List.getElem?_idxOf he]

/-- The number of Eulerian tours beginning with an edge does not depend on the edge (proof of
Corollary 5.6.3, p. 57): `ε(D, e) = ε(D, e')`. -/
@[enumerative_combinatorics "lem_5_6_p57_epsilon_eq"]
theorem numEulerianTours_eq_numEulerianTours (e e' : E) :
    D.numEulerianTours e = D.numEulerianTours e' := by
  classical
  unfold numEulerianTours
  refine Set.ncard_congr (fun l _ => l.rotate (l.idxOf e')) ?_ ?_ ?_
  · rintro l ⟨hl, -⟩
    exact ⟨(D.isEulerianTour_rotate_iff l _).mpr hl, head?_rotate_idxOf (hl.2 e')⟩
  · rintro l₁ l₂ ⟨hl₁, hh₁⟩ ⟨hl₂, hh₂⟩ h
    have hr : l₁ ~r l₂ := List.IsRotated.trans ⟨_, h⟩ (List.IsRotated.symm ⟨_, rfl⟩)
    exact eq_of_isRotated_of_head?_eq hl₁.1.2.1 hr (hh₁.trans hh₂.symm)
  · rintro m ⟨hm, hhm⟩
    refine ⟨m.rotate (m.idxOf e), ⟨(D.isEulerianTour_rotate_iff m _).mpr hm,
      head?_rotate_idxOf (hm.2 e)⟩, ?_⟩
    set l := m.rotate (m.idxOf e)
    have hl : D.IsEulerianTour l := (D.isEulerianTour_rotate_iff m _).mpr hm
    refine (eq_of_isRotated_of_head?_eq ?_ ?_ ?_).symm
    · exact hm.1.2.1
    · exact List.IsRotated.trans ⟨_, rfl⟩ ⟨_, rfl⟩
    · rw [hhm, head?_rotate_idxOf (hl.2 e')]

end FinDigraph

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

namespace FinDigraph

variable {V E : Type*} (D : FinDigraph V E)

/-- Claim 2 and the count after it (proof of Theorem 5.6.2, p. 57): if `D` is balanced and `T` is
an oriented spanning subtree with root `init e`, the number of Eulerian tours `l` with first edge
`e` and last-exit set `T(l, init e) = T` is `∏_u (outdeg u - 1)!`. (Connectedness is not
needed.) -/
@[enumerative_combinatorics "lem_5_6_p57_tours_of_tree"]
theorem ncard_eulerianTours_lastExits_eq [Fintype V] [Fintype E] (hb : D.IsBalanced) {e : E}
    {T : Finset E} (hT : D.IsOrientedTree T (D.init e)) :
    {l : List E | D.IsEulerianTour l ∧ l.head? = some e ∧ D.lastExits l (D.init e) = T}.ncard =
      ∏ u, (D.outdeg u - 1).factorial := by
  rw [← D.ncard_exitOrderings hT]
  refine Set.ncard_congr (fun l _ => fun u => D.exitOrder l u) ?_ ?_ ?_
  · rintro l ⟨hl, he, hlT⟩
    exact (D.lastExits_eq_iff_exitOrder_mem_exitOrderings hT hl he).1 hlT
  · rintro l l' ⟨hl, he, -⟩ ⟨hl', he', -⟩ h
    exact hl.eq_of_exitOrder_eq hl' (he.trans he'.symm) (congrFun h)
  · intro σ hσ
    obtain ⟨l, hl, he, hlσ⟩ := D.exists_isEulerianTour_exitOrder_eq hb hT hσ
    have hfun : (fun u => D.exitOrder l u) = σ := funext hlσ
    refine ⟨l, ⟨hl, he, ?_⟩, hfun⟩
    exact (D.lastExits_eq_iff_exitOrder_mem_exitOrderings hT hl he).2 (hfun ▸ hσ)

/-- Theorem 5.6.2, the BEST theorem, eq. (5.82) (p. 56): for a connected balanced digraph `D` and
an edge `e`, `ε(D, e) = τ(D, init e) ∏_u (outdeg u - 1)!`. -/
@[enumerative_combinatorics "thm_5_6_2"]
theorem numEulerianTours_eq [Fintype V] [Fintype E] (hc : D.Connected) (hb : D.IsBalanced)
    (e : E) :
    D.numEulerianTours e = D.numOrientedTrees (D.init e) * ∏ u, (D.outdeg u - 1).factorial := by
  classical
  -- A tour has distinct edges, so its length is at most `#E`.
  have hfin : {l : List E | D.IsEulerianTour l ∧ l.head? = some e}.Finite :=
    (List.finite_length_le E (Fintype.card E)).subset fun _ hl =>
      hl.1.1.2.1.length_le_card
  set trees := (univ : Finset (Finset E)).filter fun T => D.IsOrientedTree T (D.init e)
  have hmaps : Set.MapsTo (fun l => D.lastExits l (D.init e)) ↑hfin.toFinset ↑trees := by
    intro l hl
    rw [Set.Finite.coe_toFinset] at hl
    simpa [trees] using D.isOrientedTree_lastExits hc hl.1 hl.2
  rw [numEulerianTours, Set.ncard_eq_toFinset_card _ hfin,
    card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ T ∈ trees, #{l ∈ hfin.toFinset | D.lastExits l (D.init e) = T} =
      ∏ u, (D.outdeg u - 1).factorial := by
    intro T hT
    rw [← D.ncard_eulerianTours_lastExits_eq hb (by simpa [trees] using hT),
      ← Set.ncard_coe_finset]
    congr 1
    ext l
    simp [and_assoc]
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, numOrientedTrees]

/-- In a connected balanced digraph with two distinct vertices, every vertex has an outgoing
edge. -/
private lemma exists_init_eq_of_connected [Fintype E] (hc : D.Connected) (hb : D.IsBalanced)
    {v w : V} (hvw : v ≠ w) (u : V) : ∃ f, D.init f = u := by
  classical
  obtain ⟨x, hux⟩ : ∃ x, x ≠ u := by
    by_cases hu : u = v
    · exact ⟨w, by rw [hu]; exact hvw.symm⟩
    · exact ⟨v, fun h => hu h.symm⟩
  obtain ⟨p⟩ := hc.preconnected u x
  cases p with
  | nil => exact absurd rfl hux
  | cons hadj _ =>
    obtain ⟨-, ⟨f, hf, -⟩ | ⟨f, -, hf⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
    · exact ⟨f, hf⟩
    · have hin : 0 < D.indeg u := by
        rw [indeg]
        exact Finset.card_pos.2 ⟨f, by simp [hf]⟩
      rw [hb u, outdeg] at hin
      obtain ⟨g, hg⟩ := Finset.card_pos.1 hin
      exact ⟨g, (Finset.mem_filter.1 hg).2⟩

/-- Corollary 5.6.3 (p. 57): for a connected balanced digraph `D`, the number `τ(D, v)` of
oriented spanning subtrees with root `v` does not depend on `v`. -/
@[enumerative_combinatorics "cor_5_6_3"]
theorem numOrientedTrees_eq_of_connected_of_isBalanced [Fintype E]
    (hc : D.Connected) (hb : D.IsBalanced) (v w : V) :
    D.numOrientedTrees v = D.numOrientedTrees w := by
  rcases eq_or_ne v w with rfl | hvw
  · rfl
  have hout : ∀ u, ∃ f, D.init f = u := fun u => D.exists_init_eq_of_connected hc hb hvw u
  have : Finite V := Finite.of_surjective D.init hout
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨ev, rfl⟩ := hout v
  obtain ⟨ew, rfl⟩ := hout w
  have h := D.numEulerianTours_eq_numEulerianTours ev ew
  rw [D.numEulerianTours_eq hc hb ev, D.numEulerianTours_eq hc hb ew] at h
  exact Nat.eq_of_mul_eq_mul_right
    (Finset.prod_pos fun u _ => Nat.factorial_pos _) h

end FinDigraph

end EnumerativeCombinatorics
