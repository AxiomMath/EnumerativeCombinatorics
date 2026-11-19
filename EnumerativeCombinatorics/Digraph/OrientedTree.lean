/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Digraph.Basic

/-!
# Oriented spanning subtrees (Section 5.6)

Basic properties of an oriented spanning subtree `T` of a finite digraph `D` with root `v`
(Stanley, *Enumerative Combinatorics* Vol. 2, pp. 55-56): the local characterization by the
conditions that no edge of `T` leaves `v`, exactly one edge of `T` leaves every other vertex, and
no closed walk of positive length uses only edges of `T`; the edge count `#T + 1 = #V`; and the
connectedness of the digraph `D|_T`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

namespace FinDigraph

variable {V E : Type*} (D : FinDigraph V E)

/-- A function decreasing by one along each edge of `T` decreases by `k` along a walk of length
`k` in `T`. -/
lemma eq_add_of_isWalk {T : Finset E} {ℓ : V → ℕ}
    (hℓ : ∀ e ∈ T, ℓ (D.init e) = ℓ (D.fin e) + 1) :
    ∀ k (y z : V) (γ : Fin k → E), D.IsWalk y z γ → (∀ i, γ i ∈ T) → ℓ y = ℓ z + k := by
  intro k
  induction k with
  | zero =>
    intro y z γ h _
    rw [(D.isWalk_zero_iff _ _ γ).1 h]
    rfl
  | succ k ih =>
    intro y z γ h hγT
    rw [isWalk_succ_iff] at h
    have := ih _ z _ h.2 fun i => hγT _
    have h' := hℓ _ (hγT 0)
    rw [h.1] at h'
    omega

/-- Walks in `T` to the root `v` are unique. -/
private lemma sigma_eq_of_isWalk {T : Finset E} {v : V}
    (ha : ∀ e ∈ T, D.init e ≠ v) (hb : ∀ u, u ≠ v → ∃! e, e ∈ T ∧ D.init e = u) :
    ∀ n (γ : Fin n → E) m (δ : Fin m → E) u, D.IsWalk u v γ → (∀ i, γ i ∈ T) →
      D.IsWalk u v δ → (∀ i, δ i ∈ T) → (⟨n, γ⟩ : Σ n, Fin n → E) = ⟨m, δ⟩ := by
  intro n
  induction n with
  | zero =>
    intro γ m δ u hγ _ hδ hδT
    obtain rfl := (D.isWalk_zero_iff _ _ γ).1 hγ
    cases m with
    | zero => exact Sigma.ext rfl (heq_of_eq (funext fun i => i.elim0))
    | succ m => exact absurd ((D.isWalk_succ_iff δ).1 hδ).1 (ha _ (hδT 0))
  | succ k ih =>
    intro γ m δ u hγ hγT hδ hδT
    rw [isWalk_succ_iff] at hγ
    cases m with
    | zero =>
      rw [isWalk_zero_iff] at hδ
      exact absurd (hγ.1.trans hδ) (ha _ (hγT 0))
    | succ j =>
      rw [isWalk_succ_iff] at hδ
      have hu : u ≠ v := hδ.1 ▸ ha _ (hδT 0)
      have he : γ 0 = δ 0 := (hb u hu).unique ⟨hγT 0, hγ.1⟩ ⟨hδT 0, hδ.1⟩
      rw [he] at hγ
      have := ih (Fin.tail γ) j (Fin.tail δ) _ hγ.2 (fun i => hγT _) hδ.2 (fun i => hδT _)
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 this
      have h' := eq_of_heq h
      refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
      exact Fin.cases he (fun i => congrFun h' i) i

/-- The forward direction of `isOrientedTree_iff`, valid without finiteness. -/
private lemma isOrientedTree_imp {T : Finset E} {v : V} (hT : D.IsOrientedTree T v) :
    (∀ e ∈ T, D.init e ≠ v) ∧ (∀ u, u ≠ v → ∃! e, e ∈ T ∧ D.init e = u) ∧
      (∀ n, 1 ≤ n → ∀ (x : V) (γ : Fin n → E), D.IsWalk x x γ → ∃ t, γ t ∉ T) := by
  choose p hp huniq using hT
  -- prefixing an edge `e ∈ T` to the walk from `fin e` gives the walk from `init e`
  have hcons : ∀ e ∈ T, (⟨(p (D.fin e)).1 + 1, Fin.cons e (p (D.fin e)).2⟩ :
      Σ n, Fin n → E) = p (D.init e) := by
    intro e he
    refine huniq _ _ ⟨(D.isWalk_succ_iff _).2 ⟨by simp, by simpa using (hp _).1⟩, fun i => ?_⟩
    exact Fin.cases (by simpa using he) (fun j => by simpa using (hp _).2 j) i
  have hlen : ∀ e ∈ T, (p (D.init e)).1 = (p (D.fin e)).1 + 1 :=
    fun e he => (congrArg Sigma.fst (hcons e he)).symm
  have hv : (p v).1 = 0 := by
    rw [← huniq v ⟨0, Fin.elim0⟩ ⟨(D.isWalk_zero_iff _ _ _).2 rfl, fun i => i.elim0⟩]
  have ha : ∀ e ∈ T, D.init e ≠ v := by
    intro e he h
    have := hlen e he
    rw [h, hv] at this
    omega
  refine ⟨ha, fun u hu => ?_, ?_⟩
  · have hpu := hp u
    rcases hq : p u with ⟨n, γ⟩
    rw [hq] at hpu
    obtain ⟨hw, hγT⟩ := hpu
    cases n with
    | zero => exact absurd ((D.isWalk_zero_iff _ _ γ).1 hw) hu
    | succ k =>
      have h0 := ((D.isWalk_succ_iff γ).1 hw).1
      refine ⟨γ 0, ⟨hγT 0, h0⟩, fun e he => ?_⟩
      have h1 := hcons e he.1
      have h2 := hcons (γ 0) (hγT 0)
      rw [he.2] at h1
      rw [h0] at h2
      have hcons_eq : ∀ {a b : ℕ} {f f' : E} {α : Fin a → E} {β : Fin b → E},
          (⟨a + 1, Fin.cons f α⟩ : Σ n, Fin n → E) = ⟨b + 1, Fin.cons f' β⟩ → f = f' := by
        intro a b f f' α β h
        obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
        obtain rfl : a = b := by omega
        simpa using congrFun (eq_of_heq h2) 0
      exact hcons_eq (h1.trans h2.symm)
  · -- along a walk in `T`, the length of the walk to `v` drops by one at each step
    intro n hn x γ hγ
    by_contra h
    push Not at h
    have := D.eq_add_of_isWalk (ℓ := fun u => (p u).1) hlen n x x γ hγ h
    omega

/-- The backward direction of `isOrientedTree_iff`: following the unique edge of `T` out of each
vertex `u ≠ v` reaches `v`, since `V` is finite and `T` contains no closed walk. -/
private lemma isOrientedTree_of [Finite V] {T : Finset E} {v : V}
    (ha : ∀ e ∈ T, D.init e ≠ v) (hb : ∀ u, u ≠ v → ∃! e, e ∈ T ∧ D.init e = u)
    (hc : ∀ n, 1 ≤ n → ∀ (x : V) (γ : Fin n → E), D.IsWalk x x γ → ∃ t, γ t ∉ T) :
    D.IsOrientedTree T v := by
  classical
  choose f hfT hfi using fun u hu => (hb u hu).exists
  -- the successor of `u ≠ v` is the final vertex of the edge of `T` leaving `u`
  let s : V → V := fun u => if h : u = v then v else D.fin (f u h)
  have hwalk : ∀ k y, (∀ l < k, s^[l] y ≠ v) →
      ∃ γ : Fin k → E, D.IsWalk y (s^[k] y) γ ∧ ∀ i, γ i ∈ T := by
    intro k
    induction k with
    | zero => exact fun y _ => ⟨Fin.elim0, (D.isWalk_zero_iff _ _ _).2 rfl, fun i => i.elim0⟩
    | succ k ih =>
      intro y hy
      have hyv : y ≠ v := hy 0 (Nat.succ_pos k)
      obtain ⟨γ, hγ, hγT⟩ := ih (s y) fun l hl => by
        rw [← Function.iterate_succ_apply]
        exact hy _ (by omega)
      have hs : s y = D.fin (f y hyv) := by simp only [s, dif_neg hyv]
      refine ⟨Fin.cons (f y hyv) γ, (D.isWalk_succ_iff _).2 ⟨by simpa using hfi y hyv, ?_⟩,
        fun i => Fin.cases (by simpa using hfT y hyv) (fun j => by simpa using hγT j) i⟩
      simpa [Function.iterate_succ_apply, hs] using hγ
  have hreach : ∀ u, ∃ k, s^[k] u = v := by
    intro u
    by_contra hne
    push Not at hne
    obtain ⟨i, j, hij, hji⟩ := Finite.exists_ne_map_eq_of_infinite (fun k => s^[k] u)
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hji.symm (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by omega⟩
    obtain ⟨γ, hγ, hγT⟩ := hwalk (m + 1) (s^[i] u) fun l _ => by
      rw [← Function.iterate_add_apply]
      exact hne _
    have hcyc : s^[m + 1] (s^[i] u) = s^[i] u := by
      rw [← Function.iterate_add_apply, Nat.add_comm (m + 1) i]
      exact hji.symm
    rw [hcyc] at hγ
    obtain ⟨t, ht⟩ := hc (m + 1) (by omega) _ γ hγ
    exact ht (hγT t)
  intro u
  have hex := hreach u
  obtain ⟨γ, hγ, hγT⟩ := hwalk (Nat.find hex) u fun l hl => Nat.find_min hex hl
  rw [Nat.find_spec hex] at hγ
  exact ⟨⟨_, γ⟩, ⟨hγ, hγT⟩, fun q hq => D.sigma_eq_of_isWalk ha hb _ _ _ _ u hq.1 hq.2 hγ hγT⟩

/-- Local characterization of oriented trees (pp. 55-56): for a finite vertex set, `T` is an
oriented spanning subtree of `D` with root `v` if and only if (a) no edge of `T` has initial
vertex `v`, (b) every vertex `u ≠ v` is the initial vertex of exactly one edge of `T`, and (c)
every closed walk of positive length in `D` has an edge outside `T`. -/
@[enumerative_combinatorics "prop_5_6_p56_oriented_tree_iff"]
theorem isOrientedTree_iff [Finite V] (T : Finset E) (v : V) :
    D.IsOrientedTree T v ↔
      (∀ e ∈ T, D.init e ≠ v) ∧
      (∀ u, u ≠ v → ∃! e, e ∈ T ∧ D.init e = u) ∧
      (∀ n, 1 ≤ n → ∀ (x : V) (γ : Fin n → E), D.IsWalk x x γ → ∃ t, γ t ∉ T) :=
  ⟨D.isOrientedTree_imp, fun ⟨ha, hb, hc⟩ => D.isOrientedTree_of ha hb hc⟩

/-- An oriented spanning subtree with root `v` has one edge fewer than `D` has vertices:
`#T + 1 = #V` (p. 56). -/
@[enumerative_combinatorics "lem_5_6_p56_card_edges"]
theorem IsOrientedTree.card_add_one [Fintype V] {D : FinDigraph V E} {T : Finset E} {v : V}
    (hT : D.IsOrientedTree T v) : #T + 1 = Fintype.card V := by
  classical
  obtain ⟨ha, hb, -⟩ := D.isOrientedTree_imp hT
  -- `e ↦ init e` is a bijection from `T` onto the vertices other than `v`
  have hcard : #T = #(univ.erase v) := by
    refine Finset.card_nbij D.init (fun e he => by simpa using ha e he) ?_ ?_
    · intro e he e' he' h
      exact (hb _ (ha e he)).unique ⟨he, rfl⟩ ⟨he', h.symm⟩
    · intro u hu
      obtain ⟨e, he, -⟩ := hb u (by simpa using hu)
      exact ⟨e, he.1, he.2⟩
  rw [hcard, card_erase_of_mem (mem_univ v), card_univ]
  have := Fintype.card_pos_iff.2 ⟨v⟩
  omega

/-- If `T` is an oriented spanning subtree of `D` with root `v`, then the digraph `D|_T` is
connected (p. 56). -/
@[enumerative_combinatorics "lem_5_6_p56_connected"]
theorem IsOrientedTree.connected_restrict {D : FinDigraph V E} {T : Finset E} {v : V}
    (hT : D.IsOrientedTree T v) : (D.restrict T).Connected := by
  unfold FinDigraph.Connected
  have hreach : ∀ k (y z : V) (γ : Fin k → E), D.IsWalk y z γ → (∀ i, γ i ∈ T) →
      (SimpleGraph.fromRel fun a b =>
        ∃ e, (D.restrict T).init e = a ∧ (D.restrict T).fin e = b).Reachable y z := by
    intro k
    induction k with
    | zero =>
      intro y z γ h _
      rw [(D.isWalk_zero_iff _ _ γ).1 h]
    | succ k ih =>
      intro y z γ h hγT
      rw [isWalk_succ_iff] at h
      refine SimpleGraph.Reachable.trans ?_ (ih _ _ _ h.2 fun i => hγT _)
      by_cases hy : y = D.fin (γ 0)
      · rw [hy]
      · exact SimpleGraph.Adj.reachable
          ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hy, Or.inl ⟨⟨γ 0, hγT 0⟩, h.1, rfl⟩⟩)
  have hv : ∀ u, (SimpleGraph.fromRel fun a b =>
      ∃ e, (D.restrict T).init e = a ∧ (D.restrict T).fin e = b).Reachable u v := by
    intro u
    obtain ⟨⟨n, γ⟩, ⟨hγ, hγT⟩, -⟩ := hT u
    exact hreach n u v γ hγ hγT
  exact (SimpleGraph.connected_iff _).2 ⟨fun a b => (hv a).trans (hv b).symm, ⟨v⟩⟩

end FinDigraph

end EnumerativeCombinatorics
