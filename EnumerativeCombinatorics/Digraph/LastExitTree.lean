/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Digraph.Basic

/-!
# The last-exit tree of an Eulerian tour (Section 5.6)

Claim 1 in the proof of the BEST theorem (Stanley, *Enumerative Combinatorics* Vol. 2, p. 56):
the last exits of an Eulerian tour of a connected digraph form an oriented spanning subtree, and
(p. 57) the last-exit tree of an Eulerian tour equals an oriented tree `T` exactly when the exit
orders of the tour are compatible with `T`.

Both rest on a description of oriented trees by unique exits: walks to `v` inside an edge set `T`
are unique as soon as no edge of `T` leaves `v` and no two edges of `T` leave the same vertex.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

namespace FinDigraph

variable {V E : Type*} (D : FinDigraph V E)

/-! ### Oriented trees and unique exits -/

/-- If no edge of `T` leaves `v` and no two edges of `T` leave the same vertex, then any two walks
from `u` to `v` inside `T` are equal. -/
private theorem sigma_eq_of_isWalk_of_unique_exit {T : Finset E} {v : V}
    (ha : ∀ f ∈ T, D.init f ≠ v)
    (hb : ∀ f ∈ T, ∀ f' ∈ T, D.init f = D.init f' → f = f') :
    ∀ {n m : ℕ} {u : V} (p : Fin n → E) (p' : Fin m → E), D.IsWalk u v p → (∀ i, p i ∈ T) →
      D.IsWalk u v p' → (∀ i, p' i ∈ T) → (⟨n, p⟩ : Σ n, Fin n → E) = ⟨m, p'⟩ := by
  intro n
  induction n with
  | zero =>
    intro m u p p' hp hpT hp' hp'T
    rw [isWalk_zero_iff] at hp
    subst hp
    cases m with
    | zero => rw [Subsingleton.elim p p']
    | succ m =>
      rw [← Fin.cons_self_tail p', isWalk_cons_iff] at hp'
      exact absurd hp'.1 (ha _ (hp'T 0))
  | succ n ih =>
    intro m u p p' hp hpT hp' hp'T
    cases m with
    | zero =>
      rw [isWalk_zero_iff] at hp'
      subst hp'
      rw [← Fin.cons_self_tail p, isWalk_cons_iff] at hp
      exact absurd hp.1 (ha _ (hpT 0))
    | succ m =>
      rw [← Fin.cons_self_tail p, isWalk_cons_iff] at hp
      rw [← Fin.cons_self_tail p', isWalk_cons_iff] at hp'
      have h0 : p 0 = p' 0 := hb _ (hpT 0) _ (hp'T 0) (hp.1.trans hp'.1.symm)
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp <|
        ih (Fin.tail p) (Fin.tail p') (h0 ▸ hp.2) (fun i => hpT _) hp'.2 (fun i => hp'T _)
      rw [← Fin.cons_self_tail p, ← Fin.cons_self_tail p', h0, eq_of_heq h]

/-- An edge set with unique exits, from every vertex of which some walk inside it reaches `v`, is
an oriented spanning subtree with root `v`. -/
private theorem isOrientedTree_of_unique_exit {T : Finset E} {v : V}
    (ha : ∀ f ∈ T, D.init f ≠ v)
    (hb : ∀ f ∈ T, ∀ f' ∈ T, D.init f = D.init f' → f = f')
    (hw : ∀ u, ∃ n, ∃ p : Fin n → E, D.IsWalk u v p ∧ ∀ i, p i ∈ T) :
    D.IsOrientedTree T v := by
  intro u
  obtain ⟨n, p, hp, hpT⟩ := hw u
  refine ⟨⟨n, p⟩, ⟨hp, hpT⟩, ?_⟩
  rintro ⟨m, q⟩ ⟨hq, hqT⟩
  exact D.sigma_eq_of_isWalk_of_unique_exit ha hb q p hq hqT hp hpT

/-! ### Last exits and exit orders of a tour -/

/-- The last entry of `(A ++ f :: B).filter p`, for `p f` and `f ∉ B`, is `f` exactly when no
entry of `B` satisfies `p`. -/
private theorem getLast?_filter_append_cons_eq_some_iff {A B : List E} {f : E} (hf : f ∉ B)
    {p : E → Bool} (hp : p f = true) :
    ((A ++ f :: B).filter p).getLast? = some f ↔ ∀ g ∈ B, p g = false := by
  rw [List.filter_append, List.filter_cons_of_pos hp, List.getLast?_append, List.getLast?_cons]
  rcases hc : (B.filter p).getLast? with _ | x
  · rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at hc
    simpa using hc
  · have hx := List.mem_of_getLast? hc
    rw [List.mem_filter] at hx
    simp only [Option.getD_some, Option.some_or, Option.some.injEq]
    exact iff_of_false (fun h => hf (h ▸ hx.1)) fun h => by simp [h x hx.1] at hx

open Classical in
/-- Membership in the last-exit set, unfolded: `f ∈ T(l, v)` iff `f` is an entry of `l` with
`init f ≠ v` and no later entry of `l` leaves `init f`. -/
theorem mem_lastExits_iff {l : List E} {v : V} {f : E} :
    f ∈ D.lastExits l v ↔
      f ∈ l ∧ D.init f ≠ v ∧ ∀ g ∈ l.drop (l.idxOf f + 1), D.init g ≠ D.init f := by
  simp only [lastExits, Finset.mem_filter, List.mem_toFinset]

open Classical in
/-- For an entry `f` of a list without repetition, `f` is the last entry of the exit order at
`init f` exactly when no later entry leaves `init f`. -/
private theorem getLast?_exitOrder_eq_some_iff {l : List E} (hnd : l.Nodup) {f : E}
    (hf : f ∈ l) :
    (D.exitOrder l (D.init f)).getLast? = some f ↔
      ∀ g ∈ l.drop (l.idxOf f + 1), D.init g ≠ D.init f := by
  -- The entry `f` splits `l` as `take (idxOf f) ++ f :: drop (idxOf f + 1)`.
  have hsplit : l = l.take (l.idxOf f) ++ f :: l.drop (l.idxOf f + 1) := by
    have hlt := List.idxOf_lt_length_of_mem hf
    nth_rw 1 [← List.take_append_drop (l.idxOf f) l]
    rw [← List.getElem_cons_drop hlt, List.getElem_idxOf hlt]
  have hfB : f ∉ l.drop (l.idxOf f + 1) := by
    have h := hsplit ▸ hnd
    exact (List.nodup_cons.1 (List.Nodup.of_append_right h)).1
  have key := getLast?_filter_append_cons_eq_some_iff (A := l.take (l.idxOf f)) hfB
    (p := fun g => decide (D.init g = D.init f)) (by simp)
  rw [← hsplit] at key
  simpa [exitOrder] using key

/-- For a list without repetition, `f` is a last exit with respect to `v` exactly when it does
not leave `v` and is the last entry of the exit order at `init f`. -/
theorem mem_lastExits_iff_getLast? {l : List E} (hnd : l.Nodup) {v : V} {f : E} :
    f ∈ D.lastExits l v ↔
      D.init f ≠ v ∧ (D.exitOrder l (D.init f)).getLast? = some f := by
  rw [mem_lastExits_iff]
  refine ⟨fun ⟨hf, hv, h⟩ => ⟨hv, (D.getLast?_exitOrder_eq_some_iff hnd hf).2 h⟩,
    fun ⟨hv, h⟩ => ?_⟩
  have hf : f ∈ l := by
    have := List.mem_of_getLast? h
    simp only [exitOrder, List.mem_filter] at this
    exact this.1
  exact ⟨hf, hv, (D.getLast?_exitOrder_eq_some_iff hnd hf).1 h⟩

open Classical in
/-- Along a tour `l` beginning with `e`, an entry `f` with `fin f ≠ init e` is followed by an
entry leaving `fin f`. -/
private theorem IsTour.exists_next {l : List E} (hl : D.IsTour l) {e : E}
    (he : l.head? = some e) {f : E} (hf : f ∈ l) (hfin : D.fin f ≠ D.init e) :
    ∃ h : l.idxOf f + 1 < l.length, D.init l[l.idxOf f + 1] = D.fin f := by
  obtain ⟨hne, -, hch, hlast⟩ := hl
  have hlt := List.idxOf_lt_length_of_mem hf
  by_cases h : l.idxOf f + 1 < l.length
  · refine ⟨h, ?_⟩
    have := List.isChain_iff_getElem.1 hch (l.idxOf f) h
    rw [List.getElem_idxOf hlt] at this
    exact this.symm
  · exfalso
    apply hfin
    have hhead : l.head hne = e := Option.some.inj ((List.head?_eq_some_head hne).symm.trans he)
    have hgl : l.getLast hne = f := by
      rw [List.getLast_eq_getElem]
      have : l.length - 1 = l.idxOf f := by omega
      simp only [this, List.getElem_idxOf hlt]
    rw [← hgl, hlast, hhead]

/-- A vertex `u ≠ v` that some entry of a list without repetition leaves is left by a last exit
with respect to `v`. -/
private theorem exists_mem_lastExits_init_eq {l : List E} (hnd : l.Nodup) {u v : V}
    (huv : u ≠ v) {g : E} (hg : g ∈ l) (hgu : D.init g = u) :
    ∃ f ∈ D.lastExits l v, D.init f = u := by
  have hgσ : g ∈ D.exitOrder l u := by simp [exitOrder, hg, hgu]
  obtain ⟨x, hxl⟩ : ∃ x, (D.exitOrder l u).getLast? = some x :=
    ⟨_, List.getLast?_eq_some_getLast (List.ne_nil_of_mem hgσ)⟩
  have hxu : D.init x = u := by
    have hx := List.mem_of_getLast? hxl
    simp only [exitOrder, List.mem_filter, decide_eq_true_eq] at hx
    exact hx.2
  refine ⟨x, (D.mem_lastExits_iff_getLast? hnd).2 ⟨?_, ?_⟩, hxu⟩ <;> rw [hxu]
  exacts [huv, hxl]

open Classical in
/-- Along a tour beginning with `e`, if the last exit `f'` leaves the final vertex of the last
exit `f` (with respect to `init e`), then `f'` comes after `f`. -/
private theorem IsTour.idxOf_lt_idxOf_of_mem_lastExits {l : List E} (hl : D.IsTour l) {e : E}
    (he : l.head? = some e) {f f' : E} (hf : f ∈ D.lastExits l (D.init e))
    (hfin : D.fin f ≠ D.init e) (hf' : f' ∈ D.lastExits l (D.init e))
    (hff' : D.init f' = D.fin f) : l.idxOf f < l.idxOf f' := by
  obtain ⟨h, hinit⟩ := IsTour.exists_next D hl he (D.mem_lastExits_iff.1 hf).1 hfin
  by_contra! hle
  have hmem : l[l.idxOf f + 1] ∈ l.drop (l.idxOf f' + 1) := by
    rw [List.mem_drop_iff_getElem]
    refine ⟨l.idxOf f - l.idxOf f', by omega, ?_⟩
    simp only [show l.idxOf f' + 1 + (l.idxOf f - l.idxOf f') = l.idxOf f + 1 by omega]
  exact (D.mem_lastExits_iff.1 hf').2.2 _ hmem (hinit.trans hff'.symm)

open Classical in
/-- Along a tour beginning with `e`, from the final vertex of every last exit some walk inside the
last-exit set reaches `init e` (by induction on the number of entries from the last exit on). -/
private theorem IsTour.exists_walk_of_mem_lastExits {l : List E} (hl : D.IsTour l) {e : E}
    (he : l.head? = some e) :
    ∀ k, ∀ f ∈ D.lastExits l (D.init e), l.length - l.idxOf f ≤ k →
      ∃ n, ∃ p : Fin n → E, D.IsWalk (D.fin f) (D.init e) p ∧
        ∀ i, p i ∈ D.lastExits l (D.init e) := by
  obtain ⟨-, hnd, -, -⟩ := id hl
  intro k
  induction k with
  | zero =>
    intro f hf hk
    have := List.idxOf_lt_length_of_mem (D.mem_lastExits_iff.1 hf).1
    omega
  | succ k ih =>
    intro f hf hk
    by_cases hv : D.fin f = D.init e
    · exact ⟨0, Fin.elim0, (D.isWalk_zero_iff _ _ _).2 hv, fun i => i.elim0⟩
    obtain ⟨h, hinit⟩ := IsTour.exists_next D hl he (D.mem_lastExits_iff.1 hf).1 hv
    obtain ⟨f', hf', hf'u⟩ :=
      D.exists_mem_lastExits_init_eq hnd hv (List.getElem_mem h) hinit
    have hlt := IsTour.idxOf_lt_idxOf_of_mem_lastExits D hl he hf hv hf' hf'u
    have hlt' := List.idxOf_lt_length_of_mem (D.mem_lastExits_iff.1 hf').1
    obtain ⟨n, p, hp, hpT⟩ := ih f' hf' (by omega)
    exact ⟨n + 1, Fin.cons f' p, (D.isWalk_cons_iff _ _ _ _).2 ⟨hf'u, hp⟩, Fin.cases hf' hpT⟩

/-- In a connected digraph with an Eulerian tour beginning with `e`, every vertex other than
`init e` is left by some edge. -/
private theorem IsEulerianTour.exists_init_eq (hc : D.Connected) {l : List E}
    (hl : D.IsEulerianTour l) {e : E} (he : l.head? = some e) {u : V} (hu : u ≠ D.init e) :
    ∃ g, D.init g = u := by
  -- In a connected digraph, every vertex other than `init e` is an endpoint of an edge.
  have hend : ∃ g, D.init g = u ∨ D.fin g = u := by
    obtain ⟨p⟩ := hc.preconnected u (D.init e)
    cases p with
    | nil => exact absurd rfl hu
    | cons hadj _ =>
      rw [SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with ⟨g, hg, -⟩ | ⟨g, -, hg⟩
      · exact ⟨g, Or.inl hg⟩
      · exact ⟨g, Or.inr hg⟩
  obtain ⟨g, hg | hg⟩ := hend
  · exact ⟨g, hg⟩
  · obtain ⟨h, hinit⟩ := IsTour.exists_next D hl.1 he (hl.2 g) (hg ▸ hu)
    exact ⟨_, hinit.trans hg⟩

/-- Claim 1 in the proof of Theorem 5.6.2 (p. 56): for a connected digraph `D` and an Eulerian tour
`l` with first edge `e`, the last-exit set `T(l, init e)` is an oriented spanning subtree of `D`
with root `init e`. (Balance is not needed.) -/
@[enumerative_combinatorics "lem_5_6_p56_last_exit_tree"]
theorem isOrientedTree_lastExits (hc : D.Connected) {l : List E} (hl : D.IsEulerianTour l)
    {e : E} (he : l.head? = some e) :
    D.IsOrientedTree (D.lastExits l (D.init e)) (D.init e) := by
  obtain ⟨-, hnd, -, -⟩ := hl.1
  refine D.isOrientedTree_of_unique_exit (fun f hf => (D.mem_lastExits_iff.1 hf).2.1)
    (fun f hf f' hf' h => ?_) fun u => ?_
  · have h1 := ((D.mem_lastExits_iff_getLast? hnd).1 hf).2
    have h2 := ((D.mem_lastExits_iff_getLast? hnd).1 hf').2
    rw [h] at h1
    exact Option.some.inj (h1.symm.trans h2)
  · by_cases hu : u = D.init e
    · exact ⟨0, Fin.elim0, (D.isWalk_zero_iff _ _ _).2 hu, fun i => i.elim0⟩
    obtain ⟨g, hg⟩ := IsEulerianTour.exists_init_eq D hc hl he hu
    obtain ⟨f, hf, hfu⟩ := D.exists_mem_lastExits_init_eq hnd hu (hl.2 g) hg
    obtain ⟨n, p, hp, hpT⟩ := IsTour.exists_walk_of_mem_lastExits D hl.1 he _ f hf le_rfl
    exact ⟨n + 1, Fin.cons f p, (D.isWalk_cons_iff _ _ _ _).2 ⟨hfu, hp⟩, Fin.cases hf hpT⟩

/-- The last-exit tree is read off the exit orders (proof of Theorem 5.6.2, p. 57): for an
oriented spanning subtree `T` with root `init e` and an Eulerian tour `l` with first edge `e`,
`T(l, init e) = T` if and only if the family of exit orders `(σ_u(l))_u` lies in `Ω(D, e, T)`. -/
@[enumerative_combinatorics "lem_5_6_p57_last_exit_iff_orderings"]
theorem lastExits_eq_iff_exitOrder_mem_exitOrderings {e : E} {T : Finset E}
    (hT : D.IsOrientedTree T (D.init e)) {l : List E} (hl : D.IsEulerianTour l)
    (he : l.head? = some e) :
    D.lastExits l (D.init e) = T ↔ (fun u => D.exitOrder l u) ∈ D.exitOrderings e T := by
  classical
  obtain ⟨-, hnd, -, -⟩ := hl.1
  have hσ : ∀ u f, f ∈ D.exitOrder l u ↔ D.init f = u := fun u f => by
    simp [exitOrder, hl.2 f]
  have hhead : (D.exitOrder l (D.init e)).head? = some e := by
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 he
    simp [exitOrder]
  have hnd' : ∀ u, (D.exitOrder l u).Nodup := fun u => by
    unfold exitOrder
    exact hnd.filter _
  simp only [exitOrderings, Set.mem_ofPred_eq]
  refine ⟨fun hLT u => ?_, fun h => ?_⟩
  · refine ⟨hnd' u, fun f => hσ u f, fun hu => hu ▸ hhead, fun hu => ?_⟩
    obtain ⟨t, htT, htu⟩ := hT.exists_mem_init_eq hu
    have hlast := List.getLast?_eq_some_getLast (List.ne_nil_of_mem ((hσ u t).2 htu))
    refine ⟨_, ?_, hlast⟩
    rw [← hLT, D.mem_lastExits_iff_getLast? hnd, (hσ u _).1 (List.mem_of_getLast? hlast)]
    exact ⟨hu, hlast⟩
  · ext f
    refine ⟨fun hf => ?_, fun hfT => ?_⟩
    · obtain ⟨hv, hlf⟩ := (D.mem_lastExits_iff_getLast? hnd).1 hf
      obtain ⟨f', hf'T, hf'⟩ := (h (D.init f)).2.2.2 hv
      rw [hlf] at hf'
      exact Option.some.inj hf' ▸ hf'T
    · have hv := hT.init_ne_root hfT
      obtain ⟨f', hf'T, hf'⟩ := (h (D.init f)).2.2.2 hv
      obtain rfl := hT.eq_of_init_eq hfT hf'T ((hσ _ _).1 (List.mem_of_getLast? hf')).symm
      exact (D.mem_lastExits_iff_getLast? hnd).2 ⟨hv, hf'⟩

end FinDigraph

end EnumerativeCombinatorics
