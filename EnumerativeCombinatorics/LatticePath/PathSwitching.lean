/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.LatticePath.RightDownPath
public import EnumerativeCombinatorics.LatticePath.Splice

/-!
# Canonical intersection data and the path-switching map

The canonical intersection data `(i, j, s, t)` of an intersecting `n`-path `L` (`switchData`) are
characterized by their defining minimality properties (`IsCanonicalSwitchData`,
`switchData_eq_some_iff`). Splicing two paths at a common vertex (`splicePath`) follows the first
path up to that vertex and the second one afterwards. For `n`-paths of lattice paths in `ℕ²` with
steps `(1, 0)`, `(0, -1)`, which visit distinct points at distinct vertex numbers since `x - y`
increases by one at each step, the switched `n`-path `L*` has the same canonical intersection data
as `L`, and switching it again gives back `L`.

## Main results

* `switchData_eq_some_iff`: the characterization of the canonical intersection data.
* `IsRightDownPath.min_eq_of_pathVertexClamp_eq`: a right-down lattice path does not revisit a
  point.
* `IsCanonicalSwitchData.update_splicePath`: the switch has the same canonical intersection data.
* `IsCanonicalSwitchData.update_update_splicePath`: switching twice gives back the `n`-path.

## References

* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 1][stanley2012], Section 2.7.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable {n : ℕ}

/-- Within the range of vertex numbers, `pathVertexClamp` is the vertex itself. -/
theorem pathVertexClamp_of_lt (p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) {r : ℕ}
    (hr : r < p.1 + 1) : pathVertexClamp p r = p.2 ⟨r, hr⟩ :=
  pathVertexClamp_of_le (Nat.le_of_lt_succ hr)

/-- The defining properties of the canonical intersection data `(i, j, s, t)` of `L`: `L_i`
and `L_j` (`i ≠ j`) meet at vertex `v` (vertex number `s` of `L_i`, `t` of `L_j`); no path with
index `< i` meets another path; no vertex of `L_i` before `v` lies on another path; `v` lies on no
`L_b` with `b < j`, `b ≠ i`; and no vertex of `L_j` before vertex number `t` is `v`. -/
structure IsCanonicalSwitchData (L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ)
    (i j : Fin n) (s t : ℕ) : Prop where
  ne : i ≠ j
  le_left : s ≤ (L i).1
  le_right : t ≤ (L j).1
  vertex_eq : pathVertexClamp (L i) s = pathVertexClamp (L j) t
  min_left : ∀ a < i, ∀ b, b ≠ a → ∀ r r', pathVertexClamp (L a) r ≠ pathVertexClamp (L b) r'
  min_vertex : ∀ s' < s, ∀ b, b ≠ i → ∀ r',
    pathVertexClamp (L i) s' ≠ pathVertexClamp (L b) r'
  min_right : ∀ b < j, b ≠ i → ∀ r', pathVertexClamp (L i) s ≠ pathVertexClamp (L b) r'
  min_vertex_right : ∀ t' < t, pathVertexClamp (L j) t' ≠ pathVertexClamp (L i) s

/-- The least element of a filter of a finite linear order satisfies the predicate, and no
smaller element does. -/
theorem min'_filter_univ_spec {α : Type*} [Fintype α] [LinearOrder α] {P : α → Prop}
    [DecidablePred P] {h : (univ.filter P).Nonempty} {x : α} (hx : (univ.filter P).min' h = x) :
    P x ∧ ∀ y < x, ¬ P y := by
  subst hx
  refine ⟨(Finset.mem_filter.1 (Finset.min'_mem _ h)).2, fun y hy hPy => ?_⟩
  exact (Finset.min'_le _ y (by simpa using hPy)).not_gt hy

/-- A version of `min'_filter_univ_spec` for `Fin (m + 1)`, read through the value in `ℕ`. -/
theorem min'_filter_univ_fin_spec {m : ℕ} {P : Fin (m + 1) → Prop} [DecidablePred P]
    {h : (univ.filter P).Nonempty} {x : ℕ} (hx : ((univ.filter P).min' h : ℕ) = x) :
    ∃ hx' : x < m + 1, (univ.filter P).min' h = ⟨x, hx'⟩ ∧ P ⟨x, hx'⟩ ∧
      ∀ y : Fin (m + 1), (y : ℕ) < x → ¬ P y := by
  subst hx
  obtain ⟨h1, h2⟩ := min'_filter_univ_spec (h := h) rfl
  exact ⟨_, rfl, h1, fun y hy => h2 y hy⟩

/-- The value `(i, j, s, t)` of `switchData L` has the defining properties of the canonical
intersection data. -/
theorem isCanonicalSwitchData_of_switchData_eq_some
    {L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ} {i j : Fin n} {s t : ℕ}
    (h : switchData L = some (i, j, s, t)) : IsCanonicalSwitchData L i j s t := by
  unfold switchData at h
  split_ifs at h with hL
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hi, hj, hs, ht⟩ := h
  obtain ⟨hi1, hi2⟩ := min'_filter_univ_spec hi
  subst hi
  obtain ⟨hs0, hSE, hs1, hs2⟩ := min'_filter_univ_fin_spec hs
  obtain ⟨hj1, hj2⟩ := min'_filter_univ_spec hj
  obtain ⟨ht0, -, ht1, ht2⟩ := min'_filter_univ_fin_spec ht
  have hv := congrArg (L _).2 hSE
  rw [hSE] at hj1 hj2
  revert ht0 ht1 ht2
  rw [hj]
  intro ht0 ht1 ht2
  rw [hv] at ht1 ht2
  clear hs ht hj hSE hv
  refine ⟨hj1.1.symm, Nat.le_of_lt_succ hs0, Nat.le_of_lt_succ ht0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pathVertexClamp_of_lt _ hs0, pathVertexClamp_of_lt _ ht0, ht1]
  · exact fun a ha b hb r r' h => hi2 a ha ⟨b, hb, _, _, h⟩
  · intro s' hs' b hb r' h
    rw [pathVertexClamp_of_lt _ (by omega)] at h
    exact hs2 ⟨s', by omega⟩ hs' ⟨b, hb, _, h⟩
  · intro b hb hbi r' h
    rw [pathVertexClamp_of_lt _ hs0] at h
    exact hj2 b hb ⟨hbi, _, h⟩
  · intro t' ht' h
    rw [pathVertexClamp_of_lt _ (by omega), pathVertexClamp_of_lt _ hs0] at h
    exact ht2 ⟨t', by omega⟩ ht' h

/-- An intersecting `n`-path has canonical intersection data. -/
theorem exists_switchData_eq_some {L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ}
    (hL : IsIntersecting L) : ∃ d, switchData L = some d := by
  unfold switchData
  rw [dif_pos hL]
  exact ⟨_, rfl⟩

/-- The canonical intersection data are determined by their defining properties. -/
theorem IsCanonicalSwitchData.unique {L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ}
    {i j i' j' : Fin n} {s t s' t' : ℕ} (h : IsCanonicalSwitchData L i j s t)
    (h' : IsCanonicalSwitchData L i' j' s' t') : i = i' ∧ j = j' ∧ s = s' ∧ t = t' := by
  obtain rfl : i = i' := by
    rcases lt_trichotomy i i' with h1 | h1 | h1
    · exact (h'.min_left i h1 j h.ne.symm s t h.vertex_eq).elim
    · exact h1
    · exact (h.min_left i' h1 j' h'.ne.symm s' t' h'.vertex_eq).elim
  obtain rfl : s = s' := by
    rcases lt_trichotomy s s' with h1 | h1 | h1
    · exact (h'.min_vertex s h1 j h.ne.symm t h.vertex_eq).elim
    · exact h1
    · exact (h.min_vertex s' h1 j' h'.ne.symm t' h'.vertex_eq).elim
  obtain rfl : j = j' := by
    rcases lt_trichotomy j j' with h1 | h1 | h1
    · exact (h'.min_right j h1 h.ne.symm t h.vertex_eq).elim
    · exact h1
    · exact (h.min_right j' h1 h'.ne.symm t' h'.vertex_eq).elim
  obtain rfl : t = t' := by
    rcases lt_trichotomy t t' with h1 | h1 | h1
    · exact (h'.min_vertex_right t h1 h.vertex_eq.symm).elim
    · exact h1
    · exact (h.min_vertex_right t' h1 h'.vertex_eq.symm).elim
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- An `n`-path with canonical intersection data is intersecting. -/
theorem IsCanonicalSwitchData.isIntersecting {L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ}
    {i j : Fin n} {s t : ℕ} (h : IsCanonicalSwitchData L i j s t) : IsIntersecting L :=
  ⟨i, j, h.ne, _, _, h.vertex_eq⟩

/-- `switchData L = some (i, j, s, t)` exactly when `(i, j, s, t)` has the defining properties of
the canonical intersection data. -/
theorem switchData_eq_some_iff {L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ}
    {i j : Fin n} {s t : ℕ} :
    switchData L = some (i, j, s, t) ↔ IsCanonicalSwitchData L i j s t := by
  refine ⟨isCanonicalSwitchData_of_switchData_eq_some, fun h => ?_⟩
  obtain ⟨⟨i', j', s', t'⟩, hd⟩ := exists_switchData_eq_some h.isIntersecting
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h.unique (isCanonicalSwitchData_of_switchData_eq_some hd)
  exact hd

/-- If `switchData L = some (i, j, s, t)`, the switch of `L` splices `L i` and `L j` at `s`,
`t`. -/
theorem pathSwitch_eq_of_switchData_eq_some {L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ}
    {i j : Fin n} {s t : ℕ} (hd : switchData L = some (i, j, s, t)) :
    pathSwitch L = Function.update (Function.update L i (splicePath (L i) (L j) s t)) j
      (splicePath (L j) (L i) t s) := by
  rw [pathSwitch, hd]

/-- A nonintersecting `n`-path is its own switch. -/
theorem pathSwitch_eq_self_of_switchData_eq_none
    {L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ} (hd : switchData L = none) :
    pathSwitch L = L := by
  rw [pathSwitch, hd]

/-! ### Splicing lattice paths -/

/-- Up to the splicing vertex, a spliced path follows its first path. -/
theorem pathVertexClamp_splicePath_of_le (p q : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ)
    {s t r : ℕ} (hr : r ≤ s) :
    pathVertexClamp (splicePath p q s t) r = pathVertexClamp p r := by
  unfold pathVertexClamp splicePath
  dsimp only
  rw [if_pos (by omega)]
  exact congrArg p.2 (Fin.ext (by simp only; omega))

/-- After the splicing vertex, a spliced path follows its second path. -/
theorem pathVertexClamp_splicePath_of_lt {p q : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ}
    {s t r : ℕ} (hv : pathVertexClamp p s = pathVertexClamp q t) (hr : s < r) :
    pathVertexClamp (splicePath p q s t) r = pathVertexClamp q (r - s + t) := by
  unfold pathVertexClamp splicePath at *
  dsimp only at *
  split_ifs with h1
  · rw [show (⟨min (min r (s + (q.1 - t))) p.1, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
        Fin (p.1 + 1)) = ⟨min s p.1, Nat.lt_succ_of_le (min_le_right _ _)⟩ from
        Fin.ext (by simp only; omega), hv]
    exact congrArg q.2 (Fin.ext (by simp only; omega))
  · exact congrArg q.2 (Fin.ext (by simp only; omega))

/-- Every vertex of a spliced path is a vertex of one of the two paths. -/
theorem exists_pathVertexClamp_splicePath_eq (p q : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ)
    (s t r : ℕ) :
    (∃ r', pathVertexClamp (splicePath p q s t) r = pathVertexClamp p r') ∨
      ∃ r', pathVertexClamp (splicePath p q s t) r = pathVertexClamp q r' := by
  unfold pathVertexClamp splicePath
  dsimp only
  split_ifs
  · exact Or.inl ⟨min (min r (s + (q.1 - t))) p.1,
      congrArg p.2 (Fin.ext (by simp only; omega))⟩
  · exact Or.inr ⟨min (min r (s + (q.1 - t)) - s + t) q.1,
      congrArg q.2 (Fin.ext (by simp only; omega))⟩

/-- A lattice path is determined by its length and its vertices. -/
theorem sigma_eq_of_pathVertexClamp_eq {p q : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ}
    (h1 : p.1 = q.1) (h2 : ∀ r, pathVertexClamp p r = pathVertexClamp q r) : p = q := by
  obtain ⟨k, f⟩ := p
  obtain ⟨k', g⟩ := q
  obtain rfl : k = k' := h1
  congr
  funext r
  have := h2 r
  rwa [pathVertexClamp_of_lt _ r.2, pathVertexClamp_of_lt _ r.2] at this

/-- Splicing the two spliced paths at the same vertex recovers the first path. -/
theorem splicePath_splicePath {p q : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ} {s t : ℕ}
    (hs : s ≤ p.1) (hv : pathVertexClamp p s = pathVertexClamp q t) :
    splicePath (splicePath p q s t) (splicePath q p t s) s t = p := by
  refine sigma_eq_of_pathVertexClamp_eq (by simp only [splicePath]; omega) fun r => ?_
  by_cases hr : r ≤ s
  · rw [pathVertexClamp_splicePath_of_le _ _ hr, pathVertexClamp_splicePath_of_le _ _ hr]
  · have hv' : pathVertexClamp (splicePath p q s t) s =
        pathVertexClamp (splicePath q p t s) t := by
      rw [pathVertexClamp_splicePath_of_le _ _ le_rfl,
        pathVertexClamp_splicePath_of_le _ _ le_rfl, hv]
    rw [pathVertexClamp_splicePath_of_lt hv' (by omega),
      pathVertexClamp_splicePath_of_lt hv.symm (by omega),
      show r - s + t - t + s = r by omega]

/-! ### Right-down paths visit distinct points -/

/-- A lattice path with steps `(1, 0)`, `(0, -1)` visits distinct points at distinct vertex
numbers. -/
theorem IsRightDownPath.min_eq_of_pathVertexClamp_eq {p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ}
    (hp : IsRightDownPath p) {a b : ℕ} (h : pathVertexClamp p a = pathVertexClamp p b) :
    min a p.1 = min b p.1 := by
  have h1 := (hp.1.sub_eq_and_le_of_rightDown
    ⟨min a p.1, Nat.lt_succ_of_le (min_le_right _ _)⟩).1
  have h2 := (hp.1.sub_eq_and_le_of_rightDown
    ⟨min b p.1, Nat.lt_succ_of_le (min_le_right _ _)⟩).1
  unfold pathVertexClamp at h
  rw [h] at h1
  have : ((min a p.1 : ℕ) : ℤ) = (min b p.1 : ℕ) := by simp only at h1 h2; linarith
  exact_mod_cast this

/-! ### The switch preserves the canonical intersection data -/

section Switch

variable {L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ} {i j : Fin n} {s t : ℕ}

/-- The switched paths meet at the switching vertex. -/
theorem IsCanonicalSwitchData.isIntersecting_update (h : IsCanonicalSwitchData L i j s t) :
    IsIntersecting (Function.update (Function.update L i (splicePath (L i) (L j) s t)) j
      (splicePath (L j) (L i) t s)) := by
  refine ⟨i, j, h.ne, _, _, (?_ : pathVertexClamp _ s = pathVertexClamp _ t)⟩
  rw [Function.update_self, Function.update_of_ne h.ne, Function.update_self,
    pathVertexClamp_splicePath_of_le _ _ le_rfl, pathVertexClamp_splicePath_of_le _ _ le_rfl]
  exact h.vertex_eq

/-- For `n`-paths of right-down lattice paths, the switch has the same canonical intersection
data. -/
theorem IsCanonicalSwitchData.update_splicePath (hL : ∀ k, IsRightDownPath (L k))
    (h : IsCanonicalSwitchData L i j s t) :
    IsCanonicalSwitchData (Function.update (Function.update L i (splicePath (L i) (L j) s t)) j
      (splicePath (L j) (L i) t s)) i j s t := by
  set L' := Function.update (Function.update L i (splicePath (L i) (L j) s t)) j
    (splicePath (L j) (L i) t s) with hL'
  have hLi : L' i = splicePath (L i) (L j) s t := by
    rw [hL', Function.update_of_ne h.ne, Function.update_self]
  have hLj : L' j = splicePath (L j) (L i) t s := by rw [hL', Function.update_self]
  have hLk : ∀ k, k ≠ i → k ≠ j → L' k = L k := fun k hki hkj => by
    rw [hL', Function.update_of_ne hkj, Function.update_of_ne hki]
  have hij : i < j := lt_of_le_of_ne
    (le_of_not_gt fun hji => h.min_left j hji i h.ne t s h.vertex_eq.symm) h.ne
  have hvi : ∀ r ≤ s, pathVertexClamp (L' i) r = pathVertexClamp (L i) r := fun r hr => by
    rw [hLi, pathVertexClamp_splicePath_of_le _ _ hr]
  have hvj : ∀ r ≤ t, pathVertexClamp (L' j) r = pathVertexClamp (L j) r := fun r hr => by
    rw [hLj, pathVertexClamp_splicePath_of_le _ _ hr]
  have hmem : ∀ b, (b = i ∨ b = j) → ∀ r, ∃ c, (c = i ∨ c = j) ∧
      ∃ r', pathVertexClamp (L' b) r = pathVertexClamp (L c) r' := by
    rintro b (rfl | rfl) r
    · rw [hLi]
      rcases exists_pathVertexClamp_splicePath_eq (L b) (L j) s t r with ⟨r', h'⟩ | ⟨r', h'⟩
      · exact ⟨b, Or.inl rfl, r', h'⟩
      · exact ⟨j, Or.inr rfl, r', h'⟩
    · rw [hLj]
      rcases exists_pathVertexClamp_splicePath_eq (L b) (L i) t s r with ⟨r', h'⟩ | ⟨r', h'⟩
      · exact ⟨b, Or.inr rfl, r', h'⟩
      · exact ⟨i, Or.inl rfl, r', h'⟩
  refine ⟨h.ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLi]
    exact Nat.le_add_right _ _
  · rw [hLj]
    exact Nat.le_add_right _ _
  · rw [hvi s le_rfl, hvj t le_rfl]
    exact h.vertex_eq
  · intro a ha b hb r r' hab
    have hai : a ≠ i := ha.ne
    have haj : a ≠ j := (ha.trans hij).ne
    rw [hLk a hai haj] at hab
    by_cases hb' : b = i ∨ b = j
    · obtain ⟨c, hc, r'', hr''⟩ := hmem b hb' r'
      rw [hr''] at hab
      exact h.min_left a ha c (by rcases hc with hc | hc <;> rintro rfl <;> contradiction) r r''
        hab
    · rw [not_or] at hb'
      rw [hLk b hb'.1 hb'.2] at hab
      exact h.min_left a ha b hb r r' hab
  · intro s' hs' b hb r' hv
    rw [hvi s' hs'.le] at hv
    by_cases hbj : b = j
    · subst hbj
      rw [hLj] at hv
      by_cases hr' : r' ≤ t
      · rw [pathVertexClamp_splicePath_of_le _ _ hr'] at hv
        exact h.min_vertex s' hs' b hb r' hv
      · rw [pathVertexClamp_splicePath_of_lt h.vertex_eq.symm (by omega)] at hv
        have := (hL i).min_eq_of_pathVertexClamp_eq hv
        have := h.le_left
        omega
    · rw [hLk b hb hbj] at hv
      exact h.min_vertex s' hs' b hb r' hv
  · intro b hb hbi r' hv
    rw [hvi s le_rfl, hLk b hbi hb.ne] at hv
    exact h.min_right b hb hbi r' hv
  · intro t' ht' hv
    rw [hvj t' ht'.le, hvi s le_rfl] at hv
    exact h.min_vertex_right t' ht' hv

/-- Switching twice at the same canonical intersection data gives back the `n`-path. -/
theorem IsCanonicalSwitchData.update_update_splicePath (h : IsCanonicalSwitchData L i j s t)
    {L' : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ}
    (hL' : L' = Function.update (Function.update L i (splicePath (L i) (L j) s t)) j
      (splicePath (L j) (L i) t s)) :
    Function.update (Function.update L' i (splicePath (L' i) (L' j) s t)) j
      (splicePath (L' j) (L' i) t s) = L := by
  have hLi : L' i = splicePath (L i) (L j) s t := by
    rw [hL', Function.update_of_ne h.ne, Function.update_self]
  have hLj : L' j = splicePath (L j) (L i) t s := by rw [hL', Function.update_self]
  funext k
  by_cases hkj : k = j
  · subst hkj
    rw [Function.update_self, hLj, hLi]
    exact splicePath_splicePath h.le_right h.vertex_eq.symm
  · rw [Function.update_of_ne hkj]
    by_cases hki : k = i
    · subst hki
      rw [Function.update_self, hLi, hLj]
      exact splicePath_splicePath h.le_left h.vertex_eq
    · rw [Function.update_of_ne hki, hL', Function.update_of_ne hkj, Function.update_of_ne hki]

end Switch

end EnumerativeCombinatorics
