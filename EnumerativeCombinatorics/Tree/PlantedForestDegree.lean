/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Tree.PlantedForest

/-!
# The degree generating polynomial of planted forests (Section 5.3)

The formula `F(V, S) = (∑_v x_v)^{#V - #S - 1} ∑_{s ∈ S} x_s` for `S ≠ V`, proved by deleting
the roots (EC2 p. 29).

## Main results

* `degreeGF_univ`: `F(V, V) = 1`.
* `degreeGF_eq_sum_of_ne_univ`: deleting the roots,
  `F(V, S) = ∑_{∅ ≠ S' ⊆ V \ S} F(V \ S, S') (∑_{s ∈ S} x_s)^{#S'}` for `S ≠ V`.
* `sum_powersetCard_sum_eq'`: `∑_{#S' = j} ∑_{a ∈ S'} x_a = C(m - 1, j - 1) ∑_a x_a`.
* `degreeGF_eq_of_ne_univ`: `F(V, S) = (∑_v x_v)^{#V - #S - 1} ∑_{s ∈ S} x_s` for `S ≠ V`.

## Implementation notes

Deleting the roots `S` of a planted forest `σ` on `V` leaves a planted forest on `V \ S`
(`restrictForest`), whose roots are the vertices whose predecessor lies in `S`; the predecessors
of these vertices are recorded by a map `V \ S → Option S` (`rootMap`), which is `none` off the
roots of the restricted forest. Conversely `glueForest` attaches a planted forest on `V \ S` to
the roots `S` along such a map. The monomial of a planted forest is rewritten as the product,
over all vertices, of the variable of its predecessor (`prod_pow_numChildren`).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-! ### Iterating predecessor maps -/

/-- A vertex reaches `none` as soon as its predecessor, if any, does. -/
theorem exists_iterate_eq_none_of_parent {V : Type*} (p : V → Option V) (v : V)
    (h : ∀ w, p v = some w → ∃ j, (fun o => o.bind p)^[j] (some w) = none) :
    ∃ j, (fun o => o.bind p)^[j] (some v) = none := by
  cases hp : p v with
  | none => exact ⟨1, by simp [hp]⟩
  | some w =>
    obtain ⟨j, hj⟩ := h w hp
    exact ⟨j + 1, by rw [Function.iterate_succ_apply]; simpa [hp] using hj⟩

/-- The monomial `∏_v x_v ^ deg_σ v` of a planted forest is the product over all vertices of the
variable of their predecessor (`1` for a root). -/
theorem prod_pow_numChildren {V M : Type*} [Fintype V] [DecidableEq V] [CommMonoid M]
    (σ : PlantedForest V) (x : V → M) :
    ∏ v, x v ^ σ.numChildren v = ∏ u, (σ.parent u).elim 1 x := by
  rw [← Finset.prod_fiberwise univ σ.parent (fun u => (σ.parent u).elim 1 x),
    Fintype.prod_option]
  have : ∀ o : Option V, ∏ i ∈ univ with σ.parent i = o, (σ.parent i).elim 1 x =
      (o.elim 1 x) ^ #(univ.filter fun i => σ.parent i = o) := by
    intro o
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
  simp only [this, Option.elim_none, one_pow, one_mul, Option.elim_some]
  rfl

/-- `F(V, V) = 1` (EC2 p. 29). -/
@[enumerative_combinatorics "lem_5_3_p29_all_roots"]
theorem degreeGF_univ (V : Type*) [Fintype V] [DecidableEq V] :
    degreeGF V univ = 1 := by
  let σ₀ : PlantedForest V := ⟨fun _ => none, fun _ => ⟨1, rfl⟩⟩
  have h : (univ.filter fun σ : PlantedForest V => σ.roots = univ) = {σ₀} := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_singleton, PlantedForest.roots,
      filter_eq_self, PlantedForest.ext_iff, σ₀]
    exact ⟨fun h => funext fun v => h v trivial, fun h v _ => congrFun h v⟩
  rw [degreeGF, h, sum_singleton, prod_pow_numChildren]
  simp [σ₀]

/-! ### Deleting and attaching roots -/

section DeleteRoots

variable {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)

/-- The predecessor map of a planted forest on `V` restricted to `V \ S`: a vertex whose
predecessor lies in `S` becomes a root. -/
def restrictParent (σ : PlantedForest V) (u : ((Sᶜ : Finset V) : Set V)) :
    Option ((Sᶜ : Finset V) : Set V) :=
  (σ.parent u).bind fun w => if hw : w ∈ Sᶜ then some ⟨w, mem_coe.2 hw⟩ else none

/-- The planted forest on `V \ S` obtained from a planted forest on `V` by deleting `S`. -/
def restrictForest (σ : PlantedForest V) : PlantedForest ((Sᶜ : Finset V) : Set V) where
  parent := restrictParent S σ
  exists_iterate_eq_none := by
    suffices ∀ j (v : V), (fun o => o.bind σ.parent)^[j] (some v) = none →
        ∀ hv : v ∈ ((Sᶜ : Finset V) : Set V),
          ∃ k, (fun o => o.bind (restrictParent S σ))^[k] (some ⟨v, hv⟩) = none by
      intro u
      obtain ⟨j, hj⟩ := σ.exists_iterate_eq_none u.1
      exact this j u.1 hj u.2
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro v h hv
      apply exists_iterate_eq_none_of_parent
      intro w hw
      rw [Function.iterate_succ_apply] at h
      simp only [restrictParent] at hw
      cases hp : σ.parent v with
      | none => simp [hp] at hw
      | some w' =>
        rw [hp] at hw
        simp only [Option.bind_some] at hw
        split_ifs at hw with h'
        cases hw
        exact ih w' (by simpa [hp] using h) _

/-- For a vertex of `V \ S` whose predecessor lies in `S`, that predecessor; `none` otherwise. -/
def rootMap (σ : PlantedForest V) (u : ((Sᶜ : Finset V) : Set V)) : Option S :=
  (σ.parent u).bind fun w => if hw : w ∈ S then some ⟨w, hw⟩ else none

/-- The predecessor map on `V` obtained by attaching a planted forest `τ` on `V \ S` to `S`
along `g`: the vertices of `S` are roots, a root `u` of `τ` gets the predecessor `g u`. -/
def glueParent (τ : PlantedForest ((Sᶜ : Finset V) : Set V))
    (g : ((Sᶜ : Finset V) : Set V) → Option S) (v : V) : Option V :=
  if hv : v ∈ S then none else
    (τ.parent ⟨v, mem_coe.2 (mem_compl.2 hv)⟩).elim
      ((g ⟨v, mem_coe.2 (mem_compl.2 hv)⟩).map Subtype.val) fun w => some w.val

/-- A vertex of `S` has no predecessor in `glueParent S τ g`. -/
theorem glueParent_of_mem (τ : PlantedForest ((Sᶜ : Finset V) : Set V))
    (g : ((Sᶜ : Finset V) : Set V) → Option S) {v : V} (hv : v ∈ S) :
    glueParent S τ g v = none := by
  simp [glueParent, hv]

/-- The predecessor in `glueParent S τ g` of a vertex `u` of `V \ S` is its predecessor in `τ`,
or `g u` if `u` is a root of `τ`. -/
theorem glueParent_val (τ : PlantedForest ((Sᶜ : Finset V) : Set V))
    (g : ((Sᶜ : Finset V) : Set V) → Option S) (u : ((Sᶜ : Finset V) : Set V)) :
    glueParent S τ g u = (τ.parent u).elim ((g u).map Subtype.val) fun w => some w.val := by
  have hu : (u : V) ∉ S := mem_compl.1 (mem_coe.1 u.2)
  simp [glueParent, hu]

/-- The planted forest on `V` obtained by attaching a planted forest on `V \ S` to `S`. -/
def glueForest (τ : PlantedForest ((Sᶜ : Finset V) : Set V))
    (g : ((Sᶜ : Finset V) : Set V) → Option S) : PlantedForest V where
  parent := glueParent S τ g
  exists_iterate_eq_none := by
    have hS : ∀ v ∈ S, ∃ k, (fun o => o.bind (glueParent S τ g))^[k] (some v) = none :=
      fun v hv => ⟨1, by simp [glueParent_of_mem S τ g hv]⟩
    suffices ∀ j (u : ((Sᶜ : Finset V) : Set V)), (fun o => o.bind τ.parent)^[j] (some u) = none →
        ∃ k, (fun o => o.bind (glueParent S τ g))^[k] (some u.val) = none by
      intro v
      by_cases hv : v ∈ S
      · exact hS v hv
      · obtain ⟨j, hj⟩ := τ.exists_iterate_eq_none ⟨v, mem_coe.2 (mem_compl.2 hv)⟩
        exact this j _ hj
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro u h
      apply exists_iterate_eq_none_of_parent
      intro w hw
      rw [Function.iterate_succ_apply] at h
      rw [glueParent_val] at hw
      cases hp : τ.parent u with
      | none =>
        rw [hp] at hw
        cases hg : g u with
        | none => simp [hg] at hw
        | some s =>
          simp only [hg, Option.elim_none, Option.map_some, Option.some.injEq] at hw
          exact hS w (hw ▸ s.2)
      | some w' =>
        simp only [hp, Option.elim_some, Option.some.injEq] at hw
        subst hw
        exact ih w' (by simpa [hp] using h)

/-- The admissible values of `g u` in `glueForest S τ g`: `some s` with `s ∈ S` for a root `u` of
`τ`, and `none` otherwise. -/
def rootChoices (τ : PlantedForest ((Sᶜ : Finset V) : Set V)) (u : ((Sᶜ : Finset V) : Set V)) :
    Finset (Option S) :=
  if τ.parent u = none then univ.map Function.Embedding.some else {none}

/-- `o ∈ rootChoices S τ u` if and only if `o` is `some` exactly when `u` is a root of `τ`. -/
theorem mem_rootChoices {τ : PlantedForest ((Sᶜ : Finset V) : Set V)}
    {u : ((Sᶜ : Finset V) : Set V)} {o : Option S} :
    o ∈ rootChoices S τ u ↔ (τ.parent u = none ↔ o ≠ none) := by
  unfold rootChoices
  split_ifs with h <;> cases o <;> simp [h]

/-- Deleting `S` from `glueForest S τ g` recovers `τ`. -/
theorem restrictForest_glueForest {τ : PlantedForest ((Sᶜ : Finset V) : Set V)}
    {g : ((Sᶜ : Finset V) : Set V) → Option S} (hg : g ∈ Fintype.piFinset (rootChoices S τ)) :
    restrictForest S (glueForest S τ g) = τ := by
  ext1
  funext u
  have hgu := (mem_rootChoices S).1 (Fintype.mem_piFinset.1 hg u)
  change (glueParent S τ g u).bind _ = _
  rw [glueParent_val]
  cases hp : τ.parent u with
  | none =>
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 (hgu.1 hp)
    simp [hs, s.2]
  | some w =>
    have hw : (w : V) ∉ S := mem_compl.1 (mem_coe.1 w.2)
    simp [hw]

/-- The root map of `glueForest S τ g` is `g`. -/
theorem rootMap_glueForest {τ : PlantedForest ((Sᶜ : Finset V) : Set V)}
    {g : ((Sᶜ : Finset V) : Set V) → Option S} (hg : g ∈ Fintype.piFinset (rootChoices S τ)) :
    rootMap S (glueForest S τ g) = g := by
  funext u
  have hgu := (mem_rootChoices S).1 (Fintype.mem_piFinset.1 hg u)
  change (glueParent S τ g u).bind _ = _
  rw [glueParent_val]
  cases hp : τ.parent u with
  | none =>
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 (hgu.1 hp)
    simp [hs, s.2]
  | some w =>
    have hw : (w : V) ∉ S := mem_compl.1 (mem_coe.1 w.2)
    have hgn : g u = none := by simpa [hp] using hgu
    simp [hw, hgn]

/-- The roots of `glueForest S τ g` are exactly the vertices of `S`. -/
theorem roots_glueForest {τ : PlantedForest ((Sᶜ : Finset V) : Set V)}
    {g : ((Sᶜ : Finset V) : Set V) → Option S} (hg : g ∈ Fintype.piFinset (rootChoices S τ)) :
    (glueForest S τ g).roots = S := by
  ext v
  simp only [PlantedForest.roots, mem_filter, mem_univ, true_and]
  change glueParent S τ g v = none ↔ v ∈ S
  by_cases hv : v ∈ S
  · simp [glueParent_of_mem S τ g hv, hv]
  · obtain ⟨u, rfl⟩ : ∃ u : ((Sᶜ : Finset V) : Set V), (u : V) = v :=
      ⟨⟨v, mem_coe.2 (mem_compl.2 hv)⟩, rfl⟩
    have hgu := (mem_rootChoices S).1 (Fintype.mem_piFinset.1 hg u)
    rw [glueParent_val]
    cases hp : τ.parent u with
    | none =>
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 (hgu.1 hp)
      simp [hs, hv]
    | some w => simp [hv]

/-- For a planted forest `σ` with roots `S`, each value of `rootMap S σ` is an admissible choice
for the forest `restrictForest S σ`. -/
theorem rootMap_mem_piFinset {σ : PlantedForest V} (hσ : σ.roots = S) :
    rootMap S σ ∈ Fintype.piFinset (rootChoices S (restrictForest S σ)) := by
  refine Fintype.mem_piFinset.2 fun u => (mem_rootChoices S).2 ?_
  have hu : (u : V) ∉ S := mem_compl.1 (mem_coe.1 u.2)
  have hne : σ.parent u ≠ none := fun h => hu (hσ ▸ by simp [PlantedForest.roots, h])
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hne
  change restrictParent S σ u = none ↔ rootMap S σ u ≠ none
  by_cases hwS : w ∈ S <;> simp [restrictParent, rootMap, hw, hwS]

/-- A planted forest `σ` with roots `S` is recovered by attaching `restrictForest S σ` to `S`
along `rootMap S σ`. -/
theorem glueForest_restrictForest {σ : PlantedForest V} (hσ : σ.roots = S) :
    glueForest S (restrictForest S σ) (rootMap S σ) = σ := by
  ext1
  funext v
  change glueParent S (restrictForest S σ) (rootMap S σ) v = σ.parent v
  by_cases hv : v ∈ S
  · rw [glueParent_of_mem S _ _ hv]
    rw [← hσ] at hv
    exact ((mem_filter.1 hv).2).symm
  · obtain ⟨u, rfl⟩ : ∃ u : ((Sᶜ : Finset V) : Set V), (u : V) = v :=
      ⟨⟨v, mem_coe.2 (mem_compl.2 hv)⟩, rfl⟩
    have hne : σ.parent u ≠ none := fun h => hv (hσ ▸ by simp [PlantedForest.roots, h])
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hne
    rw [glueParent_val]
    change (restrictParent S σ u).elim _ _ = _
    by_cases hwS : w ∈ S <;> simp [restrictParent, rootMap, hw, hwS]

/-- The monomial of `glueForest S τ g` is the monomial of `τ` times the product over `V \ S` of
the variable `x_s` of `g u = some s` (`1` where `g u = none`). -/
theorem prod_pow_numChildren_glueForest {τ : PlantedForest ((Sᶜ : Finset V) : Set V)}
    {g : ((Sᶜ : Finset V) : Set V) → Option S} (hg : g ∈ Fintype.piFinset (rootChoices S τ)) :
    ∏ v, MvPolynomial.X (R := ℤ) v ^ (glueForest S τ g).numChildren v =
      varInclusion ((Sᶜ : Finset V) : Set V) (∏ u, MvPolynomial.X u ^ τ.numChildren u) *
        ∏ u, (g u).elim 1 fun s => MvPolynomial.X s.val := by
  rw [prod_pow_numChildren, prod_pow_numChildren, ← prod_mul_prod_compl S,
    prod_eq_one fun v hv => by simp [glueForest, glueParent_of_mem S τ g hv], one_mul,
    prod_subtype (p := fun v => v ∈ ((Sᶜ : Finset V) : Set V)) Sᶜ (fun _ => mem_coe.symm),
    map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun u _ => ?_
  have hgu := (mem_rootChoices S).1 (Fintype.mem_piFinset.1 hg u)
  change (glueParent S τ g u).elim _ _ = _
  rw [glueParent_val]
  cases hp : τ.parent u with
  | none =>
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 (hgu.1 hp)
    simp [hs]
  | some w =>
    have hgn : g u = none := by simpa [hp] using hgu
    simp [hgn, varInclusion]

/-- Summing over all admissible `g` the product of the variables `x_s` with `g u = some s` gives
`(∑_{s ∈ S} x_s)^{#roots τ}`. -/
theorem sum_prod_rootChoices (τ : PlantedForest ((Sᶜ : Finset V) : Set V)) :
    ∑ g ∈ Fintype.piFinset (rootChoices S τ),
        ∏ u, (g u).elim (1 : MvPolynomial V ℤ) (fun s => MvPolynomial.X s.val) =
      (∑ s ∈ S, MvPolynomial.X (R := ℤ) s) ^ #τ.roots := by
  rw [← prod_univ_sum (rootChoices S τ)
    (fun _ o => o.elim (1 : MvPolynomial V ℤ) fun s => MvPolynomial.X s.val)]
  have : ∀ u, ∑ o ∈ rootChoices S τ u, o.elim 1 (fun s => MvPolynomial.X (R := ℤ) s.val) =
      if τ.parent u = none then ∑ s ∈ S, MvPolynomial.X s else 1 := by
    intro u
    unfold rootChoices
    split_ifs
    · rw [sum_map]
      exact sum_coe_sort S MvPolynomial.X
    · simp
  rw [prod_congr rfl fun u _ => this u, prod_ite, prod_const, prod_const_one, mul_one]
  rfl

end DeleteRoots

/-- The complement of a proper subset of a finite type is nonempty. -/
theorem nonempty_compl_of_ne_univ {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}
    (hS : S ≠ univ) : Nonempty ((Sᶜ : Finset V) : Set V) := by
  obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
    by_contra! h
    exact hS (eq_univ_iff_forall.2 h)
  exact ⟨⟨v, mem_coe.2 (mem_compl.2 hv)⟩⟩

/-- Deleting the roots: for `S ≠ V`,
`F(V, S) = ∑_{∅ ≠ S' ⊆ V \ S} ι(F(V \ S, S')) (∑_{s ∈ S} x_s)^{#S'}` (EC2 p. 29). -/
@[enumerative_combinatorics "lem_5_3_p29_delete_roots"]
theorem degreeGF_eq_sum_of_ne_univ {V : Type*} [Fintype V]
    [DecidableEq V] {S : Finset V} (hS : S ≠ univ) :
    degreeGF V S =
      ∑ S' : Finset ((Sᶜ : Finset V) : Set V) with S'.Nonempty,
        varInclusion ((Sᶜ : Finset V) : Set V) (degreeGF ((Sᶜ : Finset V) : Set V) S') *
          (∑ s ∈ S, MvPolynomial.X s) ^ #S' := by
  have hU := nonempty_compl_of_ne_univ hS
  rw [sum_filter_of_ne fun S' _ h => ?_]
  swap
  · rw [nonempty_iff_ne_empty]
    rintro rfl
    apply h
    rw [degreeGF, filter_false_of_mem fun τ _ => (PlantedForest.roots_nonempty τ).ne_empty,
      sum_empty, map_zero, zero_mul]
  have hR : ∀ S' : Finset ((Sᶜ : Finset V) : Set V),
      varInclusion ((Sᶜ : Finset V) : Set V) (degreeGF ((Sᶜ : Finset V) : Set V) S') *
          (∑ s ∈ S, MvPolynomial.X s) ^ #S' =
        ∑ τ : PlantedForest ((Sᶜ : Finset V) : Set V) with τ.roots = S',
          varInclusion ((Sᶜ : Finset V) : Set V) (∏ u, MvPolynomial.X u ^ τ.numChildren u) *
            (∑ s ∈ S, MvPolynomial.X s) ^ #τ.roots := by
    intro S'
    rw [degreeGF, map_sum, sum_mul]
    exact sum_congr rfl fun τ hτ => by rw [(mem_filter.1 hτ).2]
  rw [sum_congr rfl fun S' _ => hR S', sum_fiberwise,
    sum_congr rfl fun τ _ => by rw [← sum_prod_rootChoices, mul_sum],
    ← sum_finset_product (univ.filter fun p => p.2 ∈ Fintype.piFinset (rootChoices S p.1)) univ
      (fun τ => Fintype.piFinset (rootChoices S τ)) (by simp)
      (f := fun p => varInclusion ((Sᶜ : Finset V) : Set V)
        (∏ u, MvPolynomial.X u ^ p.1.numChildren u) *
          ∏ u, (p.2 u).elim (1 : MvPolynomial V ℤ) fun s => MvPolynomial.X s.val), degreeGF]
  symm
  exact sum_nbij' (fun p => glueForest S p.1 p.2) (fun σ => (restrictForest S σ, rootMap S σ))
    (fun p hp => mem_filter.2 ⟨mem_univ _, roots_glueForest S (mem_filter.1 hp).2⟩)
    (fun σ hσ => mem_filter.2 ⟨mem_univ _, rootMap_mem_piFinset S (mem_filter.1 hσ).2⟩)
    (fun p hp => Prod.ext (restrictForest_glueForest S (mem_filter.1 hp).2)
      (rootMap_glueForest S (mem_filter.1 hp).2))
    (fun σ hσ => glueForest_restrictForest S (mem_filter.1 hσ).2)
    (fun p hp => (prod_pow_numChildren_glueForest S (mem_filter.1 hp).2).symm)

/-- For `j ≥ 1` and a finite type `U` with `m` elements,
`∑_{#S' = j} ∑_{a ∈ S'} x_a = C(m - 1, j - 1) ∑_a x_a`. -/
theorem sum_powersetCard_sum_eq' {R U : Type*} [NonAssocSemiring R] [Fintype U]
    (x : U → R) {j : ℕ} (hj : 1 ≤ j) :
    ∑ S' : Finset U with #S' = j, ∑ a ∈ S', x a =
      ((Fintype.card U - 1).choose (j - 1) : R) * ∑ a, x a := by
  classical
  have hcount : ∀ a : U, #(univ.filter fun S' : Finset U => #S' = j ∧ a ∈ S') =
      (Fintype.card U - 1).choose (j - 1) := by
    intro a
    rw [← card_univ, ← card_erase_of_mem (mem_univ a), ← card_powersetCard]
    refine card_nbij' (fun S' => S'.erase a) (insert a) ?_ ?_ ?_ ?_
    · intro S' hS'
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hS'
      simp only [mem_coe, mem_powersetCard]
      exact ⟨erase_subset_erase a (subset_univ _), by rw [card_erase_of_mem hS'.2, hS'.1]⟩
    · intro T hT
      simp only [mem_coe, mem_powersetCard] at hT
      have ha : a ∉ T := fun h => by simpa using hT.1 h
      simp only [mem_coe, mem_filter, mem_univ, true_and, mem_insert_self, and_true]
      rw [card_insert_of_notMem ha, hT.2]
      omega
    · intro S' hS'
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hS'
      exact insert_erase hS'.2
    · intro T hT
      simp only [mem_coe, mem_powersetCard] at hT
      exact erase_insert fun h => by simpa using hT.1 h
  calc ∑ S' : Finset U with #S' = j, ∑ a ∈ S', x a
      = ∑ S' : Finset U with #S' = j, ∑ a, if a ∈ S' then x a else 0 := by
        refine sum_congr rfl fun S' _ => ?_
        rw [sum_ite_mem, univ_inter]
    _ = ∑ a, ∑ S' : Finset U with #S' = j, if a ∈ S' then x a else 0 := sum_comm
    _ = ∑ a, ((Fintype.card U - 1).choose (j - 1) : R) * x a := by
        refine sum_congr rfl fun a _ => ?_
        rw [← sum_filter, sum_const, filter_filter, hcount a, nsmul_eq_mul]
    _ = _ := (mul_sum ..).symm

/-- For `m ≥ 1`,
`∑_{j=1}^m C(m-1, j-1) z^{m-j} y^j = (y + z)^{m-1} y`. -/
theorem sum_Icc_choose_mul_pow_mul_pow {R : Type*} [CommSemiring R] (y z : R) {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Icc 1 m, ((m - 1).choose (j - 1) : R) * z ^ (m - j) * y ^ j = (y + z) ^ (m - 1) * y := by
  rw [add_pow, sum_mul, Nat.sub_add_cancel hm]
  refine sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_Icc, mem_range] at ha ⊢
    omega
  · intro a ha
    simp only [mem_Icc, mem_range] at ha ⊢
    omega
  · intro a ha
    simp only [mem_Icc] at ha
    omega
  · intro a _
    simp
  · intro a ha
    simp only [mem_Icc] at ha
    obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
    rw [Nat.add_sub_cancel, show m - (i + 1) = m - 1 - i by omega]
    ring

/-- On a nonempty finite type, `univ` is the only nonempty finset with all the elements. -/
theorem filter_nonempty_and_card_eq_card {U : Type*} [Fintype U] [Nonempty U] :
    (univ.filter fun S' : Finset U => S'.Nonempty ∧ #S' = Fintype.card U) = {univ} := by
  ext S'
  simp only [mem_filter, mem_univ, true_and, mem_singleton, card_eq_iff_eq_univ]
  exact ⟨And.right, fun h => ⟨h ▸ univ_nonempty, h⟩⟩

/-- For `1 ≤ j`, filtering by `S'.Nonempty ∧ #S' = j` is the same as filtering by `#S' = j`. -/
theorem filter_nonempty_and_card_eq {U : Type*} [Fintype U] {j : ℕ} (hj : 1 ≤ j) :
    (univ.filter fun S' : Finset U => S'.Nonempty ∧ #S' = j) = univ.filter fun S' => #S' = j :=
  filter_congr fun S' _ => ⟨And.right, fun h => ⟨card_pos.1 (by omega), h⟩⟩

/-- Version of `degreeGF_eq_of_ne_univ` for every `V` with `Fintype.card V = n`, proved by
strong induction on `n`. -/
theorem degreeGF_eq_of_card_eq_of_ne_univ (n : ℕ) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}, Fintype.card V = n → S ≠ univ →
      degreeGF V S =
        (∑ v, MvPolynomial.X v) ^ (Fintype.card V - #S - 1) * ∑ s ∈ S, MvPolynomial.X s := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ S hn hS
  have hU := nonempty_compl_of_ne_univ hS
  have hm : Fintype.card ((Sᶜ : Finset V) : Set V) = Fintype.card V - #S :=
    (Fintype.card_coe _).trans (card_compl S)
  set m := Fintype.card ((Sᶜ : Finset V) : Set V) with hm_def
  have hm1 : 1 ≤ m := Fintype.card_pos
  set y : MvPolynomial V ℤ := ∑ s ∈ S, MvPolynomial.X s with hy
  set z : MvPolynomial V ℤ := ∑ u : ((Sᶜ : Finset V) : Set V), MvPolynomial.X u.val with hz
  have hsum : ∑ v, MvPolynomial.X (R := ℤ) v = y + z := by
    rw [← sum_add_sum_compl S, hz,
      sum_subtype (p := fun v => v ∈ ((Sᶜ : Finset V) : Set V)) Sᶜ (fun _ => mem_coe.symm)]
  rw [degreeGF_eq_sum_of_ne_univ hS, hsum, ← hm, ← hy]
  by_cases hS0 : S = ∅
  · have hy0 : y = 0 := by rw [hy, hS0, sum_empty]
    rw [hy0, mul_zero]
    exact sum_eq_zero fun S' hS' => by rw [zero_pow (card_ne_zero.2 (mem_filter.1 hS').2), mul_zero]
  have hlt : m < n := by
    have h1 : 0 < #S := card_pos.2 (nonempty_iff_ne_empty.2 hS0)
    have h2 : #S ≤ Fintype.card V := card_le_univ S
    omega
  rw [← sum_fiberwise_of_maps_to (g := card) (t := Icc 1 m) fun S' hS' =>
    mem_Icc.2 ⟨card_pos.2 (mem_filter.1 hS').2, card_le_univ S'⟩,
    ← sum_Icc_choose_mul_pow_mul_pow y z hm1]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_Icc] at hj
  rw [filter_filter]
  obtain rfl | hjm := eq_or_lt_of_le hj.2
  · rw [filter_nonempty_and_card_eq_card, sum_singleton, degreeGF_univ, map_one, one_mul,
      card_univ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, one_mul]
  · have hterm : ∀ S' ∈ univ.filter fun S' : Finset ((Sᶜ : Finset V) : Set V) =>
        S'.Nonempty ∧ #S' = j,
        varInclusion ((Sᶜ : Finset V) : Set V) (degreeGF ((Sᶜ : Finset V) : Set V) S') * y ^ #S' =
          z ^ (m - j - 1) * y ^ j * ∑ a ∈ S', MvPolynomial.X a.val := by
      intro S' hS'
      rw [mem_filter] at hS'
      have hne : S' ≠ univ := by
        rintro rfl
        rw [card_univ] at hS'
        omega
      rw [ih m hlt rfl hne, hS'.2.2]
      simp only [map_mul, map_pow, map_sum, varInclusion, MvPolynomial.rename_X, hz]
      ring
    rw [sum_congr rfl hterm, ← mul_sum, filter_nonempty_and_card_eq hj.1,
      sum_powersetCard_sum_eq' (fun a : ((Sᶜ : Finset V) : Set V) => MvPolynomial.X a.val) hj.1,
      ← hz]
    obtain ⟨k, hk⟩ : ∃ k, m - j = k + 1 := ⟨m - j - 1, by omega⟩
    rw [show m - j - 1 = k by omega, hk, ← hm_def]
    ring

/-- The degree generating polynomial: for `S ≠ V`,
`F(V, S) = (∑_{v ∈ V} x_v)^{#V - #S - 1} ∑_{s ∈ S} x_s` (EC2 p. 29). -/
@[enumerative_combinatorics "lem_5_3_p29_root_set_degree_gf"]
theorem degreeGF_eq_of_ne_univ {V : Type*} [Fintype V]
    [DecidableEq V] {S : Finset V} (hS : S ≠ univ) :
    degreeGF V S =
      (∑ v, MvPolynomial.X v) ^ (Fintype.card V - #S - 1) * ∑ s ∈ S, MvPolynomial.X s :=
  degreeGF_eq_of_card_eq_of_ne_univ _ rfl hS

end EnumerativeCombinatorics
