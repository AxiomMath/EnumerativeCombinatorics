/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Digraph.Basic

/-!
# Exit orders and the greedy construction of Eulerian tours (Section 5.6)

Three steps of the proof of the BEST theorem (Theorem 5.6.2 of Stanley, *Enumerative
Combinatorics* Vol. 2, p. 57): an Eulerian tour is determined by its first edge and its exit
orders; the count of entries and exits along a trail; and Claim 2, the greedy construction of an
Eulerian tour from a family of exit orderings `σ ∈ Ω(D, e, T)`.

The greedy construction is carried out through *compatible* lists: nonempty trails beginning
with `e` whose exit order at every vertex `x` is a prefix of `σ x`. A compatible list that cannot
be extended by one edge ends at `init e`, and the tree condition forces it to use every edge.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

namespace FinDigraph

variable {V E : Type*} (D : FinDigraph V E)

/-! ### Exit orders as filters -/

/-- The exit order of `l` at `u` is the sublist of edges of `l` with initial vertex `u`. -/
lemma exitOrder_eq_filter [DecidableEq V] (l : List E) (u : V) :
    D.exitOrder l u = l.filter fun f => D.init f = u := by
  unfold exitOrder
  convert rfl

/-- An edge occurs in the exit order of `l` at `u` iff it occurs in `l` and starts at `u`. -/
lemma mem_exitOrder {l : List E} {u : V} {f : E} :
    f ∈ D.exitOrder l u ↔ f ∈ l ∧ D.init f = u := by
  classical
  simp [exitOrder_eq_filter]

/-- The exit order of a concatenation is the concatenation of the exit orders. -/
lemma exitOrder_append (l₁ l₂ : List E) (u : V) :
    D.exitOrder (l₁ ++ l₂) u = D.exitOrder l₁ u ++ D.exitOrder l₂ u := by
  classical
  simp [exitOrder_eq_filter]

/-- The exit order of `f :: l` at `u` is `f` followed by the exit order of `l` at `u` if `f` starts
at `u`, and the exit order of `l` at `u` otherwise. -/
lemma exitOrder_cons [DecidableEq V] (f : E) (l : List E) (u : V) :
    D.exitOrder (f :: l) u = if D.init f = u then f :: D.exitOrder l u else D.exitOrder l u := by
  simp only [exitOrder_eq_filter, List.filter_cons, decide_eq_true_eq]

/-! ### Counting the edges of a list -/

private lemma countP_eq_card_filter_iff [Fintype E] {l : List E} (hl : l.Nodup) (p : E → Prop)
    [DecidablePred p] :
    l.countP (fun f => p f) ≤ #(univ.filter p) ∧
      (l.countP (fun f => p f) = #(univ.filter p) ↔ ∀ f, p f → f ∈ l) := by
  classical
  have h1 : l.countP (fun f => p f) = #(l.toFinset.filter p) := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter _)]
    congr 1
    ext
    simp
  have hsub : l.toFinset.filter p ⊆ univ.filter p := fun f hf => by simp_all
  refine ⟨h1 ▸ card_le_card hsub, fun h f hf => ?_, fun h => ?_⟩
  · have := eq_of_subset_of_card_le hsub (h1 ▸ h.ge)
    have hf' : f ∈ univ.filter p := by simp [hf]
    rw [← this] at hf'
    simp only [mem_filter, List.mem_toFinset] at hf'
    exact hf'.1
  · rw [h1]
    congr 1
    ext f
    simpa using h f

/-! ### Walks -/

/-! ### Entering and leaving along a trail -/

/-- Entering and leaving along a trail (proof of Theorem 5.6.2, p. 57): for a nonempty list
`g₁ ⋯ g_m` of edges with `fin gᵢ = init gᵢ₊₁` and every vertex `x`,
`#{i : init gᵢ = x} + δ_{x, fin g_m} = #{i : fin gᵢ = x} + δ_{x, init g₁}`. -/
@[enumerative_combinatorics "lem_5_6_p57_trail_degree_count"]
theorem countP_init_add_eq_countP_fin_add [DecidableEq V] {g : List E} (hne : g ≠ [])
    (hg : g.IsChain fun a b => D.fin a = D.init b) (x : V) :
    g.countP (fun f => D.init f = x) + (if x = D.fin (g.getLast hne) then 1 else 0) =
      g.countP (fun f => D.fin f = x) + (if x = D.init (g.head hne) then 1 else 0) := by
  induction g with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    rcases t with _ | ⟨b, t⟩
    · simp only [List.countP_cons, List.countP_nil, List.getLast_singleton, List.head_cons,
        decide_eq_true_eq]
      simp only [@eq_comm _ x]
      omega
    · obtain ⟨hab, ht⟩ := List.isChain_cons_cons.1 hg
      have := ih (List.cons_ne_nil b t) ht
      simp only [List.getLast_cons (List.cons_ne_nil b t), List.head_cons, List.countP_cons,
        decide_eq_true_eq, @eq_comm _ x, hab] at this ⊢
      omega

/-! ### An Eulerian tour is determined by its first edge and its exit orders -/

private lemma eq_of_exitOrder_eq_append {p r r' : List E}
    (hc : (p ++ r).IsChain fun a b => D.fin a = D.init b)
    (hc' : (p ++ r').IsChain fun a b => D.fin a = D.init b)
    (hσ : ∀ u, D.exitOrder (p ++ r) u = D.exitOrder (p ++ r') u)
    (hlen : r.length = r'.length) (hhead : p = [] → r.head? = r'.head?) : r = r' := by
  classical
  induction r generalizing p r' with
  | nil => exact (List.length_eq_zero_iff.1 hlen.symm).symm
  | cons a s ih =>
    rcases r' with _ | ⟨a', s'⟩
    · simp at hlen
    obtain rfl : a = a' := by
      rcases List.eq_nil_or_concat p with rfl | ⟨q, b, rfl⟩
      · simpa using hhead rfl
      · have hba : D.fin b = D.init a :=
          (List.isChain_append.1 hc).2.2 b (by simp) a (by simp)
        have hba' : D.fin b = D.init a' :=
          (List.isChain_append.1 hc').2.2 b (by simp) a' (by simp)
        have := hσ (D.fin b)
        rw [exitOrder_append, exitOrder_append, exitOrder_cons,
          exitOrder_cons, if_pos hba.symm, if_pos hba'.symm] at this
        exact (List.cons.inj (List.append_cancel_left this)).1
    congr 1
    refine ih (p := p ++ [a]) (by simpa using hc) (by simpa using hc') (by simpa using hσ)
      (by simpa using hlen) (by simp)

/-! ### The greedy construction -/

/-- A predicate on lists without repetition that holds for some list holds for a list that cannot
be extended by one element. -/
private lemma exists_maximal_append {α : Type*} [Finite α] {C : List α → Prop}
    (hC : ∀ l, C l → l.Nodup) {l₀ : List α} (h₀ : C l₀) : ∃ l, C l ∧ ∀ g, ¬ C (l ++ [g]) := by
  have := Fintype.ofFinite α
  suffices ∀ k l, C l → Fintype.card α - l.length = k → ∃ l', C l' ∧ ∀ g, ¬ C (l' ++ [g]) from
    this _ _ h₀ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro l hl hk
    by_cases h : ∃ g, C (l ++ [g])
    · obtain ⟨g, hg⟩ := h
      have := (hC _ hg).length_le_card
      simp only [List.length_append, List.length_singleton] at this
      exact ih _ (by simp only [List.length_append, List.length_singleton]; omega) _ hg rfl
    · exact ⟨l, hl, not_exists.1 h⟩

private lemma exitOrder_singleton_isPrefix {e : E} {σ : V → List E}
    (hhead : (σ (D.init e)).head? = some e) (x : V) : D.exitOrder [e] x <+: σ x := by
  classical
  rw [exitOrder_cons]
  split_ifs with hx
  · subst hx
    obtain ⟨R, hR⟩ : ∃ R, σ (D.init e) = e :: R := by
      rcases h : σ (D.init e) with _ | ⟨a, R⟩
      · simp [h] at hhead
      · simp only [h, List.head?_cons, Option.some.injEq] at hhead
        exact ⟨R, by rw [hhead]⟩
    rw [hR]
    simp [exitOrder_eq_filter]
  · simp [exitOrder_eq_filter]

/-- A compatible list that cannot be extended by one edge has exhausted the exit ordering at its
final vertex. -/
private lemma exitOrder_getLast_eq {e : E} {σ : V → List E}
    (hmem : ∀ u f, f ∈ σ u ↔ D.init f = u) {Γ : List E} (hne : Γ ≠ [])
    (hhd : Γ.head? = some e) (hc : Γ.IsChain fun a b => D.fin a = D.init b)
    (hΓ : ∀ x, D.exitOrder Γ x <+: σ x)
    (hmax : ∀ g, ¬ ((Γ ++ [g]).head? = some e ∧
      (Γ ++ [g]).IsChain (fun a b => D.fin a = D.init b) ∧
        ∀ x, D.exitOrder (Γ ++ [g]) x <+: σ x)) :
    D.exitOrder Γ (D.fin (Γ.getLast hne)) = σ (D.fin (Γ.getLast hne)) := by
  classical
  set w := D.fin (Γ.getLast hne)
  obtain ⟨R, hR⟩ := hΓ w
  rcases R with _ | ⟨g, R⟩
  · simpa using hR
  · exfalso
    have hgw : D.init g = w := (hmem w g).1 (by rw [← hR]; simp)
    refine hmax g ⟨?_, ?_, fun x => ?_⟩
    · rw [List.head?_append, hhd]
      rfl
    · refine List.isChain_append.2 ⟨hc, List.isChain_singleton _, fun a ha b hb => ?_⟩
      rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff] at ha
      simp only [List.head?_cons, Option.mem_some_iff] at hb
      subst ha hb
      exact hgw.symm
    · rw [exitOrder_append, exitOrder_cons]
      split_ifs with hx
      · subst hx
        rw [hgw, ← hR]
        simp [exitOrder_eq_filter]
      · simpa [exitOrder_eq_filter] using hΓ x

/-- If a compatible list contains every edge leaving the root, and every edge entering a vertex
all of whose out-edges it contains, then it contains every edge. -/
private lemma mem_of_forall_isPrefix {r : V} {T : Finset E} (hT : D.IsOrientedTree T r)
    {σ : V → List E} {Γ : List E} (hΓ : ∀ x, D.exitOrder Γ x <+: σ x) (hnd : ∀ u, (σ u).Nodup)
    (hmem : ∀ u f, f ∈ σ u ↔ D.init f = u)
    (hlast : ∀ u, u ≠ r → ∃ f ∈ T, (σ u).getLast? = some f)
    (hroot : ∀ f, D.init f = r → f ∈ Γ)
    (hfin : ∀ y, (∀ f, D.init f = y → f ∈ Γ) → ∀ f, D.fin f = y → f ∈ Γ) (f : E) : f ∈ Γ := by
  -- A prefix of a list without repetition containing its last entry is the whole list.
  have eq_of_isPrefix_of_getLast_mem {P L : List E} (h : P <+: L) (hL : L.Nodup) {t : E}
      (ht : L.getLast? = some t) (htP : t ∈ P) : P = L := by
    obtain ⟨R, rfl⟩ := h
    rcases R.eq_nil_or_concat with rfl | ⟨R', g, rfl⟩
    · simp
    · exfalso
      obtain rfl : t = g := by simpa using ht.symm
      exact List.disjoint_of_nodup_append hL htP (by simp)
  have h6 : ∀ u t, (σ u).getLast? = some t → t ∈ Γ → ∀ f, D.init f = u → f ∈ Γ := by
    intro u t ht htΓ g hg
    have := eq_of_isPrefix_of_getLast_mem (hΓ u) (hnd u) ht
      ((D.mem_exitOrder).2 ⟨htΓ, (hmem u t).1 (List.mem_of_getLast? ht)⟩)
    exact ((D.mem_exitOrder).1 (this ▸ (hmem u g).2 hg)).1
  have h7 : ∀ n x (γ : Fin n → E), D.IsWalk x r γ → (∀ i, γ i ∈ T) →
      ∀ f, D.init f = x → f ∈ Γ := by
    intro n
    induction n with
    | zero =>
      rintro x γ ⟨xs, hx0, hxl, -⟩ -
      obtain rfl : x = r := by
        rw [← hx0, ← hxl]
        rfl
      exact hroot
    | succ n ih =>
      intro x γ hγ hT'
      obtain ⟨hinit, htail⟩ := (D.isWalk_succ_iff _).1 hγ
      have hf : γ 0 ∈ Γ := hfin _ (ih _ _ htail fun i => hT' i.succ) _ rfl
      by_cases hxr : x = r
      · rw [hxr]
        exact hroot
      · obtain ⟨t, htT, ht⟩ := hlast x hxr
        have htx : D.init t = x := (hmem x t).1 (List.mem_of_getLast? ht)
        exact h6 x t ht (hT.eq_of_init_eq (hT' 0) htT (hinit.trans htx.symm) ▸ hf)
  obtain ⟨⟨n, γ⟩, ⟨hγ, hγT⟩, -⟩ := hT (D.init f)
  exact h7 n _ γ hγ hγT f rfl

/-- The greedy construction, with the conditions of `σ ∈ Ω(D, e, T)` unpacked: a compatible list
that cannot be extended by one edge is an Eulerian tour with exit orders `σ`. -/
private lemma greedy_core [Fintype E] (hb : D.IsBalanced) {e : E} {T : Finset E}
    (hT : D.IsOrientedTree T (D.init e)) {σ : V → List E}
    (hnd : ∀ u, (σ u).Nodup) (hmem : ∀ u f, f ∈ σ u ↔ D.init f = u)
    (hhead : (σ (D.init e)).head? = some e)
    (hlast : ∀ u, u ≠ D.init e → ∃ f ∈ T, (σ u).getLast? = some f) :
    ∃ l, D.IsEulerianTour l ∧ l.head? = some e ∧ ∀ u, D.exitOrder l u = σ u := by
  classical
  let C : List E → Prop := fun Γ => Γ.head? = some e ∧
    Γ.IsChain (fun a b => D.fin a = D.init b) ∧ ∀ x, D.exitOrder Γ x <+: σ x
  -- A list is without repetition as soon as all its exit orders are.
  have nodup_of_forall_exitOrder_nodup {Γ : List E} (h : ∀ x, (D.exitOrder Γ x).Nodup) :
      Γ.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro a
    have := (List.nodup_iff_count_le_one.1 (h (D.init a))) a
    rwa [exitOrder_eq_filter, List.count_filter (by simp)] at this
  have hCnd : ∀ Γ, C Γ → Γ.Nodup := fun Γ h =>
    nodup_of_forall_exitOrder_nodup fun x => (h.2.2 x).sublist.nodup (hnd x)
  obtain ⟨Γ, hΓ, hΓmax⟩ := exists_maximal_append hCnd
    (⟨rfl, List.isChain_singleton _, D.exitOrder_singleton_isPrefix hhead⟩ : C [e])
  have hne : Γ ≠ [] := by
    rintro rfl
    simp [C] at hΓ
  have hΓnd := hCnd Γ hΓ
  have hhd : Γ.head hne = e := by
    rw [← Option.some_inj, ← List.head?_eq_some_head]
    exact hΓ.1
  have hout := fun x => countP_eq_card_filter_iff hΓnd (fun f => D.init f = x)
  have hin := fun x => countP_eq_card_filter_iff hΓnd (fun f => D.fin f = x)
  have hbal : ∀ x, #(univ.filter fun f => D.fin f = x) = #(univ.filter fun f => D.init f = x) :=
    fun x => by
      have := hb x
      rw [indeg_eq_card_filter, outdeg_eq_card_filter] at this
      convert this
  have htc := D.countP_init_add_eq_countP_fin_add hne hΓ.2.1
  rw [hhd] at htc
  have h3 := D.exitOrder_getLast_eq hmem hne hΓ.1 hΓ.2.1 hΓ.2.2 hΓmax
  set w := D.fin (Γ.getLast hne) with hw
  have h3' : ∀ f, D.init f = w → f ∈ Γ := fun f hf =>
    ((D.mem_exitOrder).1 (h3 ▸ (hmem w f).2 hf)).1
  have hwv : w = D.init e := by
    by_contra hwv
    have h1 := htc w
    have h2 := (hout w).2.2 h3'
    have h4 := (hin w).1
    rw [if_pos rfl, if_neg hwv] at h1
    rw [hbal] at h4
    omega
  have h5 : ∀ y, (∀ f, D.init f = y → f ∈ Γ) → ∀ f, D.fin f = y → f ∈ Γ := by
    intro y hy
    have h1 := htc y
    rw [← hwv] at h1
    have h2 := (hout y).2.2 hy
    refine (hin y).2.1 ?_
    rw [hbal]
    split_ifs at h1 <;> omega
  have h8 := D.mem_of_forall_isPrefix hT hΓ.2.2 hnd hmem hlast (hwv ▸ h3') h5
  refine ⟨Γ, ⟨⟨hne, hΓnd, hΓ.2.1, ?_⟩, h8⟩, hΓ.1, fun u => ?_⟩
  · rw [hhd, ← hw, hwv]
  · refine (hΓ.2.2 u).eq_of_length (le_antisymm (hΓ.2.2 u).length_le ?_)
    exact ((hnd u).subperm fun f hf => (D.mem_exitOrder).2 ⟨h8 f, (hmem u f).1 hf⟩).length_le

/-! ### The three statements -/

/-- An Eulerian tour is determined by its first edge and its exit orders (proof of
Theorem 5.6.2, p. 57): two Eulerian tours with the same first edge and the same exit order at
every vertex are equal. -/
@[enumerative_combinatorics "lem_5_6_p57_exit_order_injective"]
theorem IsEulerianTour.eq_of_exitOrder_eq {D : FinDigraph V E} {l l' : List E}
    (hl : D.IsEulerianTour l) (hl' : D.IsEulerianTour l') (hhead : l.head? = l'.head?)
    (hσ : ∀ u, D.exitOrder l u = D.exitOrder l' u) : l = l' := by
  obtain ⟨⟨-, hnd, hc, -⟩, hall⟩ := hl
  obtain ⟨⟨-, hnd', hc', -⟩, hall'⟩ := hl'
  have hlen : l.length = l'.length :=
    ((List.perm_ext_iff_of_nodup hnd hnd').2 fun a => ⟨fun _ => hall' a, fun _ => hall a⟩).length_eq
  exact D.eq_of_exitOrder_eq_append (p := []) hc hc' hσ hlen fun _ => hhead

/-- Claim 2 in the proof of Theorem 5.6.2, the greedy construction (p. 57): if `D` is balanced,
`T` is an oriented spanning subtree with root `init e` and `σ ∈ Ω(D, e, T)`, then there is an
Eulerian tour with first edge `e` whose exit order at every vertex `u` is `σ u`. (Connectedness
is not needed.) -/
@[enumerative_combinatorics "lem_5_6_p57_greedy_tour"]
theorem exists_isEulerianTour_exitOrder_eq [Fintype E] (hb : D.IsBalanced) {e : E}
    {T : Finset E} (hT : D.IsOrientedTree T (D.init e)) {σ : V → List E}
    (hσ : σ ∈ D.exitOrderings e T) :
    ∃ l, D.IsEulerianTour l ∧ l.head? = some e ∧ ∀ u, D.exitOrder l u = σ u :=
  D.greedy_core hb hT (fun u => (hσ u).1) (fun u => (hσ u).2.1) ((hσ _).2.2.1 rfl)
    (fun u => (hσ u).2.2.2)

end FinDigraph

end EnumerativeCombinatorics
