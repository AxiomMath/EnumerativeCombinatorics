/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Digraph.Basic
public import EnumerativeCombinatorics.Digraph.TransferMatrix
public import EnumerativeCombinatorics.Digraph.BEST
public import EnumerativeCombinatorics.Digraph.DeBruijnGraph
public import EnumerativeCombinatorics.Digraph.LaplacianEigenvalues
public import EnumerativeCombinatorics.Digraph.Laplacian

/-!
# De Bruijn sequences

## De Bruijn sequences from Eulerian tours of the de Bruijn graph (Section 5.6)

The correspondence of Stanley, *Enumerative Combinatorics* Vol. 2 (1999), pp. 63-65, between
Eulerian tours of the de Bruijn graph `D_n` and binary de Bruijn sequences of degree `n`: the
edges of a tour `E` of `D_n` are the circular factors of length `n` of the word `β(E)` of their
last letters; `β` is a bijection from the Eulerian tours of `D_n` onto the de Bruijn sequences of
degree `n`; and the number `B₀(n)` of de Bruijn sequences beginning with `n` zeros is the number
`ε(D_n, 0ⁿ)` of Eulerian tours of `D_n` whose first edge is the loop `0ⁿ`.

Lists and binary words are indexed from `0`: the `i`-th edge `e_{i+1}` of a tour `l` is `l[i]`,
and the `k`-th letter `w_{k+1}` of an edge word `w` is `w k`.

## The eigenvalues of the de Bruijn graph and the number of de Bruijn sequences (pp. 63-65)

For `n ≥ 1`, the power `A(D_n)^{n-1}` of the adjacency matrix of the de Bruijn graph `D_n` is
the all-ones matrix; the characteristic polynomial of `A(D_n)` is `x^{2^{n-1}-1} (x - 2)` and that
of the Laplacian `L(D_n)` is `x (x - 2)^{2^{n-1}-1}` (Lemma 5.6.14). Consequently the number
`B₀(n)` of binary de Bruijn sequences of degree `n` beginning with `n` zeros is `2^{2^{n-1}-n}`,
and the number `B(n)` of all binary de Bruijn sequences of degree `n` is `2^{2^{n-1}}`
(Corollary 5.6.15).
-/

@[expose] public section

namespace EnumerativeCombinatorics

variable {n : ℕ}

/-- The letter `t` of the edge of index `j mod r` of a list `l` of `r` edge words of `D_n`
(`false` when `t ≥ n` or `l = []`). -/
private def cell (l : List (Fin n → Bool)) (j t : ℕ) : Bool :=
  if ht : t < n then (l.getD (j % l.length) fun _ => false) ⟨t, ht⟩ else false

/-- The letter of index `j mod r` of a binary word `a` of length `r`. -/
private def bit (a : List Bool) (j : ℕ) : Bool := a.getD (j % a.length) false

private lemma cell_of_lt {l : List (Fin n → Bool)} {p : ℕ} (hp : p < l.length) (k : Fin n) :
    cell l p k = l[p] k := by
  unfold cell
  rw [dif_pos k.2, Nat.mod_eq_of_lt hp, List.getD_eq_getElem _ _ hp]

private lemma cell_mod (l : List (Fin n → Bool)) (j t : ℕ) :
    cell l (j % l.length) t = cell l j t := by
  simp [cell]

private lemma cell_add_mul (l : List (Fin n → Bool)) (j m t : ℕ) :
    cell l (j + m * l.length) t = cell l j t := by
  simp [cell, Nat.add_mul_mod_self_right]

private lemma bit_of_lt {a : List Bool} {p : ℕ} (hp : p < a.length) : bit a p = a[p] := by
  unfold bit
  rw [Nat.mod_eq_of_lt hp, List.getD_eq_getElem _ _ hp]

private lemma bit_mod (a : List Bool) (j : ℕ) : bit a (j % a.length) = bit a j := by
  simp [bit]

private lemma bit_mod_add (a : List Bool) (j m : ℕ) : bit a (j % a.length + m) = bit a (j + m) := by
  simp [bit, Nat.mod_add_mod]

private lemma bit_add_mul (a : List Bool) (j m : ℕ) : bit a (j + m * a.length) = bit a j := by
  simp [bit, Nat.add_mul_mod_self_right]

private lemma mod_cancel {L x y m : ℕ} (hx : x < L) (h : (x + m) % L = (y + m) % L) :
    x = y % L := by
  have := Nat.ModEq.add_right_cancel' m h
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt hx] at this

/-- The word `β(l)` has one letter for each edge of `l`. -/
lemma length_deBruijnWordOfTour (l : List (Fin n → Bool)) :
    (deBruijnWordOfTour l).length = l.length := by
  simp [deBruijnWordOfTour]

private lemma cell_last (hn : 1 ≤ n) {l : List (Fin n → Bool)} (hl : 0 < l.length) (j : ℕ) :
    cell l j (n - 1) = bit (deBruijnWordOfTour l) j := by
  have hj := Nat.mod_lt j hl
  -- The last letter of a word of length `n` is its letter `n - 1`.
  have getLastD_ofFn (w : Fin n → Bool) :
      (List.ofFn w).getLastD false = w ⟨n - 1, by omega⟩ := by
    have : 0 < n := hn
    simp [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, this]
  rw [← cell_mod, cell_of_lt hj ⟨n - 1, by omega⟩, bit, length_deBruijnWordOfTour,
    List.getD_eq_getElem _ _ (by simpa [length_deBruijnWordOfTour] using hj)]
  simp only [deBruijnWordOfTour, List.getElem_map]
  rw [getLastD_ofFn]

/-- The cyclic chain condition: the letter `t + 1` of each edge is the letter `t` of the next
edge, indices of edges taken modulo the length. -/
private def CycChain (l : List (Fin n → Bool)) : Prop :=
  ∀ j t, t + 1 < n → cell l j (t + 1) = cell l (j + 1) t

private lemma fin_eq_init_iff (a b : Fin n → Bool) :
    (deBruijnDigraph n).fin a = (deBruijnDigraph n).init b ↔
      ∀ t (ht : t + 1 < n), a ⟨t + 1, ht⟩ = b ⟨t, by omega⟩ := by
  simp only [deBruijnDigraph, funext_iff]
  exact ⟨fun h t ht => h ⟨t, by omega⟩, fun h i => h i (by omega)⟩

private lemma cycChain_of_isTour {l : List (Fin n → Bool)} (h : (deBruijnDigraph n).IsTour l) :
    CycChain l := by
  obtain ⟨hne, -, hch, hcl⟩ := h
  intro j t ht
  have hL : 0 < l.length := List.length_pos_iff.2 hne
  rw [List.isChain_iff_getElem] at hch
  rw [← cell_mod, ← cell_mod l (j + 1)]
  have hj := Nat.mod_lt j hL
  rcases Nat.lt_or_ge (j % l.length + 1) l.length with h | h
  · have e : (j + 1) % l.length = j % l.length + 1 := by
      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h]
    rw [e, cell_of_lt hj ⟨t + 1, ht⟩, cell_of_lt h ⟨t, by omega⟩]
    exact (fin_eq_init_iff _ _).1 (hch _ h) t ht
  · have e : (j + 1) % l.length = 0 := by
      rw [← Nat.mod_add_mod, show j % l.length + 1 = l.length by omega, Nat.mod_self]
    have e2 : j % l.length = l.length - 1 := by omega
    rw [e, e2, cell_of_lt (by omega) ⟨t + 1, ht⟩, cell_of_lt hL ⟨t, by omega⟩]
    simpa [List.getLast_eq_getElem, List.head_eq_getElem] using (fin_eq_init_iff _ _).1 hcl t ht

private lemma isTour_iff {l : List (Fin n → Bool)} :
    (deBruijnDigraph n).IsTour l ↔ l ≠ [] ∧ l.Nodup ∧ CycChain l := by
  refine ⟨fun h => ⟨h.1, h.2.1, cycChain_of_isTour h⟩, ?_⟩
  rintro ⟨hne, hnd, hc⟩
  have hL := List.length_pos_iff.2 hne
  refine ⟨hne, hnd, ?_, ?_⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    rw [fin_eq_init_iff]
    intro t ht
    rw [← cell_of_lt (by omega) ⟨t + 1, ht⟩, ← cell_of_lt hi ⟨t, by omega⟩]
    exact hc i t ht
  · rw [fin_eq_init_iff]
    intro t ht
    rw [List.getLast_eq_getElem, List.head_eq_getElem, ← cell_of_lt (by omega) ⟨t + 1, ht⟩,
      ← cell_of_lt hL ⟨t, by omega⟩, hc _ _ ht, Nat.sub_add_cancel hL,
      ← cell_mod l l.length, Nat.mod_self]

/-- The letters of the edges of a tour are letters of `β`: `l[p] k` is the letter of index
`p + k + 1 - n` (modulo the length) of `β(l)`. -/
private lemma cell_eq_bit (hn : 1 ≤ n) {l : List (Fin n → Bool)} (hl : 0 < l.length)
    (h : CycChain l) (p k : ℕ) (hk : k < n) :
    cell l p k = bit (deBruijnWordOfTour l) (p + (n * l.length + 1 - n) + k) := by
  have hM : n ≤ n * l.length := Nat.le_mul_of_pos_right n hl
  -- Iterating the cyclic chain condition `m` times.
  have iter (m : ℕ) : ∀ j t, t + m < n → cell l j (t + m) = cell l (j + m) t := by
    induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro j t ht
      rw [show t + (m + 1) = t + 1 + m by omega, ih j (t + 1) (by omega), h (j + m) t (by omega)]
      rfl
  have := iter (n - 1 - k) (p + (n * l.length + 1 - n) + k) k (by omega)
  rw [show k + (n - 1 - k) = n - 1 by omega, cell_last hn hl] at this
  rw [this, show p + (n * l.length + 1 - n) + k + (n - 1 - k) = p + n * l.length by omega,
    cell_add_mul]

private lemma length_of_isEulerianTour {l : List (Fin n → Bool)}
    (h : (deBruijnDigraph n).IsEulerianTour l) : l.length = 2 ^ n := by
  classical
  obtain ⟨⟨-, hnd, -⟩, hall⟩ := h
  rw [← List.toFinset_card_of_nodup hnd,
    show l.toFinset = Finset.univ from Finset.eq_univ_of_forall (by simpa using hall)]
  simp

private lemma take_eq_replicate_iff' {a : List Bool} (h : n ≤ a.length) :
    a.take n = List.replicate n false ↔ ∀ k (hk : k < n), a[k]'(by omega) = false := by
  simp [List.ext_getElem_iff, List.getElem_take, h]

/-- The edges of a tour `E = e₁ ⋯ e_r` of the de Bruijn graph `D_n`, `n ≥ 1`, are circular factors
of `β(E) = c₁ ⋯ c_r`: `(e_i)_k = c_{i-n+k}` for `1 ≤ i ≤ r` and `1 ≤ k ≤ n`, subscripts of `c`
modulo `r` (pp. 63-64). Indexed from `0`, the letter `k` of the edge `l[i]` is the term of index
`(i + k + 1 - n) mod r` of `β(l)`. -/
@[enumerative_combinatorics "lem_5_6_p63_tour_edge_word"]
theorem getElem_deBruijnWordOfTour_eq {n : ℕ} (hn : 1 ≤ n) {l : List (Fin n → Bool)}
    (hl : (deBruijnDigraph n).IsTour l) (i : Fin l.length) (k : Fin n) :
    (deBruijnWordOfTour l)[(((i : ℤ) + k + 1 - n) % l.length).toNat]? = some (l[i] k) := by
  obtain ⟨hne, -, hc⟩ := isTour_iff.1 hl
  have hL := List.length_pos_iff.2 hne
  have hM : n ≤ n * l.length := Nat.le_mul_of_pos_right n hL
  have key : (((i : ℤ) + k + 1 - n) % l.length).toNat =
      (i + (n * l.length + 1 - n) + k) % l.length := by
    have h1 : (((i + (n * l.length + 1 - n) + k : ℕ) : ℤ)) =
        ((i : ℤ) + k + 1 - n) + n * l.length := by
      omega
    have h2 : ((i : ℤ) + k + 1 - n) % l.length =
        (((i + (n * l.length + 1 - n) + k) % l.length : ℕ) : ℤ) := by
      rw [Int.natCast_mod, h1, Int.add_mul_emod_self_right]
    rw [h2, Int.toNat_natCast]
  have hlt : (i + (n * l.length + 1 - n) + k) % l.length < (deBruijnWordOfTour l).length := by
    simpa [length_deBruijnWordOfTour] using Nat.mod_lt _ hL
  have bit_mod_length (j : ℕ) :
      bit (deBruijnWordOfTour l) (j % l.length) = bit (deBruijnWordOfTour l) j := by
    simpa [length_deBruijnWordOfTour] using bit_mod (deBruijnWordOfTour l) j
  rw [key, List.getElem?_eq_getElem hlt, ← bit_of_lt hlt, bit_mod_length,
    ← cell_eq_bit hn hL hc _ _ k.2, cell_of_lt i.2]
  rfl

private lemma isDeBruijnSeq_deBruijnWordOfTour (hn : 1 ≤ n) {l : List (Fin n → Bool)}
    (hl : (deBruijnDigraph n).IsEulerianTour l) : IsDeBruijnSeq n (deBruijnWordOfTour l) := by
  obtain ⟨hne, hnd, hc⟩ := isTour_iff.1 hl.1
  have hL := List.length_pos_iff.2 hne
  have hlen := length_of_isEulerianTour hl
  have hM : n ≤ n * l.length := Nat.le_mul_of_pos_right n hL
  have cell_mod_add (j m t : ℕ) : cell l (j % l.length + m) t = cell l (j + m) t := by
    simp [cell, Nat.mod_add_mod]
  have fac : ∀ (i : ℕ) (k : Fin n) (h),
      (deBruijnWordOfTour l)[(i + k) % (deBruijnWordOfTour l).length]'h =
        cell l (i + (n - 1)) k := by
    intro i k h
    rw [cell_eq_bit hn hL hc _ _ k.2, ← bit_of_lt h, bit_mod,
      show i + (n - 1) + (n * l.length + 1 - n) + k =
        (i + k) + n * (deBruijnWordOfTour l).length by
          rw [length_deBruijnWordOfTour]; omega,
      bit_add_mul]
  refine ⟨by rw [length_deBruijnWordOfTour, hlen], fun b => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 (hl.2 b)
  refine ⟨⟨(p + (n * l.length + 1 - n)) % l.length, by
    simpa [length_deBruijnWordOfTour] using Nat.mod_lt _ hL⟩, fun k => ?_, ?_⟩
  · rw [fac]
    dsimp only
    rw [cell_mod_add, show p + (n * l.length + 1 - n) + (n - 1) = p + n * l.length by omega,
      cell_add_mul, cell_of_lt hp]
  · intro i' hi'
    have hi'L : (i' : ℕ) < l.length := by simpa [length_deBruijnWordOfTour] using i'.2
    have heq : l[(i' + (n - 1)) % l.length]'(Nat.mod_lt _ hL) = l[p] := by
      funext k
      rw [← cell_of_lt (Nat.mod_lt _ hL), cell_mod, ← fac i' k
        (by simpa [length_deBruijnWordOfTour] using Nat.mod_lt _ hL)]
      exact hi' k
    rw [hnd.getElem_inj_iff] at heq
    apply Fin.ext
    apply mod_cancel hi'L (m := n - 1)
    rw [heq, show p + (n * l.length + 1 - n) + (n - 1) = p + n * l.length by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]

private lemma eq_of_deBruijnWordOfTour_eq (hn : 1 ≤ n) {l l' : List (Fin n → Bool)}
    (hl : (deBruijnDigraph n).IsTour l) (hl' : (deBruijnDigraph n).IsTour l')
    (he : deBruijnWordOfTour l = deBruijnWordOfTour l') : l = l' := by
  obtain ⟨hne, -, hc⟩ := isTour_iff.1 hl
  obtain ⟨hne', -, hc'⟩ := isTour_iff.1 hl'
  have hL := List.length_pos_iff.2 hne
  have hL' := List.length_pos_iff.2 hne'
  have hlen : l.length = l'.length := by
    simpa [length_deBruijnWordOfTour] using congrArg List.length he
  apply List.ext_getElem hlen
  intro p h1 h2
  funext k
  rw [← cell_of_lt h1, ← cell_of_lt h2, cell_eq_bit hn hL hc _ _ k.2,
    cell_eq_bit hn hL' hc' _ _ k.2, he, hlen]

private lemma nodup_ofFn_bit {a : List Bool} (ha : IsDeBruijnSeq n a) (c : ℕ) :
    (List.ofFn fun (p : Fin a.length) (k : Fin n) => bit a (p + c + k)).Nodup := by
  have hL : 0 < a.length := ha.1 ▸ Nat.two_pow_pos n
  rw [List.nodup_ofFn]
  intro p p' hpp
  have hfac : ∀ (q : Fin a.length) (k : Fin n),
      a[((q + c) % a.length + k) % a.length]'(Nat.mod_lt _ hL) = bit a (q + c + k) := by
    intro q k
    rw [← bit_of_lt (Nat.mod_lt _ hL), bit_mod, bit_mod_add]
  obtain ⟨i0, -, huniq0⟩ := ha.2 fun k => bit a (p + c + k)
  have e1 := huniq0 ⟨(p + c) % a.length, Nat.mod_lt _ hL⟩ (fun k => hfac p k)
  have e2 := huniq0 ⟨(p' + c) % a.length, Nat.mod_lt _ hL⟩
    (fun k => (hfac p' k).trans (congrFun hpp k).symm)
  apply Fin.ext
  have := mod_cancel p.2 (congrArg Fin.val (e1.trans e2.symm))
  rwa [Nat.mod_eq_of_lt p'.2] at this

private lemma exists_isEulerianTour_of_isDeBruijnSeq (hn : 1 ≤ n) {a : List Bool}
    (ha : IsDeBruijnSeq n a) :
    ∃ l, (deBruijnDigraph n).IsEulerianTour l ∧ deBruijnWordOfTour l = a := by
  have hL : 0 < a.length := ha.1 ▸ Nat.two_pow_pos n
  have hM : n ≤ n * a.length := Nat.le_mul_of_pos_right n hL
  obtain ⟨c, hc_def⟩ : ∃ c, c = n * a.length + 1 - n := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin a.length → Fin n → Bool,
      f = fun (p : Fin a.length) (k : Fin n) => bit a (p + c + k) := ⟨_, rfl⟩
  obtain ⟨l, hl_def⟩ : ∃ l, l = List.ofFn f := ⟨_, rfl⟩
  have hll : l.length = a.length := by rw [hl_def, List.length_ofFn]
  have hcell : ∀ j t, t < n → cell l j t = bit a (j + c + t) := by
    intro j t ht
    rw [← cell_mod, cell_of_lt (by rw [hll]; exact Nat.mod_lt _ hL) ⟨t, ht⟩]
    subst hl_def
    simp only [List.getElem_ofFn, hf, List.length_ofFn]
    simp only [Nat.add_assoc, bit_mod_add]
  have facA : ∀ i k h, a[(i + k) % a.length]'h = bit a (i + k) := by
    intro i k h
    rw [← bit_of_lt h, bit_mod]
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hnd : l.Nodup := by
    rw [hl_def, hf]
    exact nodup_ofFn_bit ha c
  have hcc : CycChain l := by
    intro j t ht
    rw [hcell _ _ ht, hcell _ _ (by omega)]
    congr 1
    omega
  have hall : ∀ e, e ∈ l := by
    intro e
    obtain ⟨i, hi, -⟩ := ha.2 e
    rw [hl_def, List.mem_ofFn]
    refine ⟨⟨(i + (n - 1)) % a.length, Nat.mod_lt _ hL⟩, funext fun k => ?_⟩
    rw [hf]
    dsimp only
    rw [Nat.add_assoc, bit_mod_add,
      show i + (n - 1) + (c + k) = i + k + n * a.length by omega, bit_add_mul, ← hi k, facA]
  refine ⟨l, ⟨isTour_iff.2 ⟨hne, hnd, hcc⟩, hall⟩, ?_⟩
  apply List.ext_getElem (by rw [length_deBruijnWordOfTour, hll])
  intro p h1 h2
  rw [← bit_of_lt h1, ← cell_last hn (by omega) p, hcell _ _ (by omega),
    show p + c + (n - 1) = p + n * a.length by omega, bit_add_mul, bit_of_lt h2]

/-- Example 5.6.12 (p. 63): for `n ≥ 1`, `β` is a bijection from the Eulerian tours of the de
Bruijn graph `D_n` (lists of edges with a first edge, not taken up to rotation) onto the binary
de Bruijn sequences of degree `n`. -/
@[enumerative_combinatorics "ex_5_6_12c"]
theorem bijOn_deBruijnWordOfTour {n : ℕ} (hn : 1 ≤ n) :
    Set.BijOn deBruijnWordOfTour {l | (deBruijnDigraph n).IsEulerianTour l}
      {a | IsDeBruijnSeq n a} :=
  ⟨fun _ hl => isDeBruijnSeq_deBruijnWordOfTour hn hl,
    fun _ hl _ hl' he => eq_of_deBruijnWordOfTour_eq hn hl.1 hl'.1 he,
    fun _ ha => exists_isEulerianTour_of_isDeBruijnSeq hn ha⟩

private lemma getElem_deBruijnWordOfTour_of_lt (hn : 1 ≤ n) {l : List (Fin n → Bool)}
    (hl : (deBruijnDigraph n).IsTour l) (k : Fin n) (h : (k : ℕ) < (deBruijnWordOfTour l).length)
    (h' : n - 1 < l.length) : (deBruijnWordOfTour l)[(k : ℕ)] = l[n - 1] k := by
  obtain ⟨hne, -, hc⟩ := isTour_iff.1 hl
  have hL := List.length_pos_iff.2 hne
  have hM : n ≤ n * l.length := Nat.le_mul_of_pos_right n hL
  rw [← cell_of_lt h', cell_eq_bit hn hL hc _ _ k.2,
    show n - 1 + (n * l.length + 1 - n) + k = k + n * (deBruijnWordOfTour l).length by
      rw [length_deBruijnWordOfTour]; omega,
    bit_add_mul, bit_of_lt h]

private lemma image_deBruijnWordOfTour_zero (hn : 1 ≤ n) :
    {a : List Bool | IsDeBruijnSeq n a ∧ a.take n = List.replicate n false} =
      deBruijnWordOfTour '' {l : List (Fin n → Bool) |
        (deBruijnDigraph n).IsEulerianTour l ∧ l[n - 1]? = some fun _ => false} := by
  have hn2 : n < 2 ^ n := Nat.lt_two_pow_self
  ext a
  constructor
  · rintro ⟨hdb, htake⟩
    obtain ⟨l, hl, rfl⟩ := exists_isEulerianTour_of_isDeBruijnSeq hn hdb
    have hlen := length_of_isEulerianTour hl
    refine ⟨l, ⟨hl, ?_⟩, rfl⟩
    rw [List.getElem?_eq_getElem (by omega)]
    congr 1
    funext k
    rw [take_eq_replicate_iff' (by rw [length_deBruijnWordOfTour]; omega)] at htake
    rw [← getElem_deBruijnWordOfTour_of_lt hn hl.1 k (by rw [length_deBruijnWordOfTour]; omega)]
    exact htake k k.2
  · rintro ⟨l, ⟨hl, hz⟩, rfl⟩
    have hlen := length_of_isEulerianTour hl
    refine ⟨isDeBruijnSeq_deBruijnWordOfTour hn hl, ?_⟩
    rw [take_eq_replicate_iff' (by rw [length_deBruijnWordOfTour]; omega)]
    intro k hk
    obtain ⟨h', hz⟩ := List.getElem?_eq_some_iff.1 hz
    rw [getElem_deBruijnWordOfTour_of_lt hn hl.1 ⟨k, hk⟩ _ h', hz]

private lemma image_rotate_zero :
    (fun l : List (Fin n → Bool) => l.rotate (n - 1)) '' {l : List (Fin n → Bool) |
        (deBruijnDigraph n).IsEulerianTour l ∧ l[n - 1]? = some fun _ => false} =
      {l | (deBruijnDigraph n).IsEulerianTour l ∧ l.head? = some fun _ => false} := by
  have hn2 : n < 2 ^ n := Nat.lt_two_pow_self
  ext l'
  constructor
  · rintro ⟨l, ⟨hl, hz⟩, rfl⟩
    have hlen := length_of_isEulerianTour hl
    exact ⟨((deBruijnDigraph n).isEulerianTour_rotate_iff _ _).2 hl,
      by rw [List.head?_rotate (by omega), hz]⟩
  · rintro ⟨hl, hz⟩
    have hlen := length_of_isEulerianTour hl
    refine ⟨l'.rotate (l'.length - (n - 1)),
      ⟨((deBruijnDigraph n).isEulerianTour_rotate_iff _ _).2 hl, ?_⟩, ?_⟩
    · rw [List.getElem?_eq_getElem (by simp only [List.length_rotate]; omega), List.getElem_rotate]
      simp only [show (n - 1 + (l'.length - (n - 1))) % l'.length = 0 by
        rw [Nat.add_sub_cancel' (by omega), Nat.mod_self]]
      rwa [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hz
    · dsimp only
      rw [List.rotate_rotate, Nat.sub_add_cancel (by omega), List.rotate_length]

/-- For `n ≥ 1`, the number `B₀(n)` of de Bruijn sequences of degree `n` beginning with `n` zeros
is the number `ε(D_n, 0ⁿ)` of Eulerian tours of the de Bruijn graph `D_n` whose first edge is the
loop `0ⁿ` at the vertex `0^{n-1}` (proof of Corollary 5.6.15, p. 65). -/
@[enumerative_combinatorics "ex_5_6_12d"]
theorem numDeBruijnZero_eq_numEulerianTours {n : ℕ} (hn : 1 ≤ n) :
    numDeBruijnZero n = (deBruijnDigraph n).numEulerianTours (fun _ => false) := by
  unfold numDeBruijnZero FinDigraph.numEulerianTours
  rw [image_deBruijnWordOfTour_zero hn,
    ((bijOn_deBruijnWordOfTour hn).injOn.mono fun l hl => hl.1).ncard_image, ← image_rotate_zero,
    (List.rotate_injective _).injOn.ncard_image]

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Polynomial Finset

/-- The power `n - 1` of the adjacency matrix `A(D_n)` of the de Bruijn graph, with entries in
any commutative semiring, is the all-ones matrix `J` (p. 64; the forward direction of the
equivalence of `A^{n-1} = J` with Lemma 5.6.13). -/
@[enumerative_combinatorics "lem_5_6_p64_adj_pow"]
theorem adjMatrix_deBruijnDigraph_pow (R : Type*) [CommSemiring R] {n : ℕ} (hn : 1 ≤ n)
    (u v : Fin (n - 1) → Bool) :
    ((deBruijnDigraph n).adjMatrix (fun _ => (1 : R)) ^ (n - 1)) u v = 1 := by
  classical
  rw [FinDigraph.adjMatrix_pow_apply, FinDigraph.walkWeight]
  obtain ⟨γ, hγ, huniq⟩ := existsUnique_isWalk_deBruijnDigraph hn u v
  have hw : (deBruijnDigraph n).walks (n - 1) u v = {γ} := by
    ext δ
    simp only [FinDigraph.walks, mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨huniq δ, fun h => h ▸ hγ⟩
  simp [hw]

/-- The rows of the adjacency matrix with unit weights sum to the outdegrees. -/
private lemma sum_adjMatrix_one_row {V E R : Type*} [Fintype V] [Fintype E] [CommSemiring R]
    (D : FinDigraph V E) (u : V) :
    ∑ w, D.adjMatrix (fun _ => (1 : R)) u w = D.outdeg u := by
  classical
  simp only [FinDigraph.adjMatrix, FinDigraph.outdeg, sum_const, nsmul_one]
  rw [card_eq_sum_card_fiberwise (f := D.fin) (t := univ) (fun _ _ => mem_univ _)]
  push_cast
  refine sum_congr rfl fun w _ => ?_
  congr 2
  ext e
  simp

/-- The trace of the adjacency matrix with unit weights counts the loops. -/
private lemma trace_adjMatrix_one {V E R : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [CommSemiring R] (D : FinDigraph V E) :
    (D.adjMatrix (fun _ => (1 : R))).trace = #(univ.filter fun e => D.init e = D.fin e) := by
  classical
  simp only [Matrix.trace, Matrix.diag, FinDigraph.adjMatrix, sum_const, nsmul_one]
  rw [card_eq_sum_card_fiberwise (f := D.init) (t := univ) (fun _ _ => mem_univ _)]
  push_cast
  refine sum_congr rfl fun w _ => ?_
  congr 2
  ext e
  simp only [mem_filter, mem_univ, true_and]
  grind

/-- An edge word of `D_n` is a loop if and only if it is constant. -/
private lemma deBruijn_init_eq_fin_iff {n : ℕ} (hn : 1 ≤ n) (e : Fin n → Bool) :
    (deBruijnDigraph n).init e = (deBruijnDigraph n).fin e ↔ e = fun _ => e ⟨0, hn⟩ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hstep : ∀ (i : ℕ) (hi : i + 1 < n), e ⟨i, by omega⟩ = e ⟨i + 1, hi⟩ := fun i hi =>
      congrFun h ⟨i, by omega⟩
    have hall : ∀ (k : ℕ) (hk : k < n), e ⟨k, hk⟩ = e ⟨0, hn⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro hk; rw [← hstep k hk, ih]
    funext i
    exact hall i i.2
  · funext i
    simp only [deBruijnDigraph]
    rw [h]

/-- The de Bruijn graph `D_n`, `n ≥ 1`, has exactly two loops, `0ⁿ` and `1ⁿ`. -/
private lemma card_loops_deBruijnDigraph {n : ℕ} (hn : 1 ≤ n) :
    #(univ.filter fun e => (deBruijnDigraph n).init e = (deBruijnDigraph n).fin e) = 2 := by
  have : univ.filter (fun e => (deBruijnDigraph n).init e = (deBruijnDigraph n).fin e) =
      {fun _ => false, fun _ => true} := by
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      deBruijn_init_eq_fin_iff hn]
    constructor
    · intro h
      cases hb : e ⟨0, hn⟩ <;> rw [hb] at h <;> simp [h]
    · rintro (h | h) <;> subst h <;> rfl
  rw [this, card_pair]
  intro h
  simpa using congrFun h ⟨0, hn⟩

/-- The characteristic polynomial of `A(D_n)` over `ℂ`. -/
private lemma charpoly_adjMatrix_deBruijnDigraph_complex {n : ℕ} (hn : 1 ≤ n) :
    ((deBruijnDigraph n).adjMatrix (fun _ => (1 : ℂ))).charpoly =
      X ^ (2 ^ (n - 1) - 1) * (X - 2) := by
  -- The trace of `A(D_n)` is `2`.
  have htrace : ((deBruijnDigraph n).adjMatrix (fun _ => (1 : ℂ))).trace = 2 := by
    rw [trace_adjMatrix_one, card_loops_deBruijnDigraph hn]
    norm_num
  -- `A(D_n) J = 2 J`: every row of `A(D_n)` sums to `2`.
  have hmul : (deBruijnDigraph n).adjMatrix (fun _ => (1 : ℂ)) *
        (deBruijnDigraph n).adjMatrix (fun _ => (1 : ℂ)) ^ (n - 1) =
      (2 : ℂ) • (deBruijnDigraph n).adjMatrix (fun _ => (1 : ℂ)) ^ (n - 1) := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.smul_apply, adjMatrix_deBruijnDigraph_pow ℂ hn, mul_one,
      sum_adjMatrix_one_row, outdeg_deBruijnDigraph hn, smul_eq_mul]
    norm_num
  set A := (deBruijnDigraph n).adjMatrix (fun _ => (1 : ℂ))
  set s := A.charpoly.roots
  have hsplit : A.charpoly.Splits := IsAlgClosed.splits _
  have hcard : Multiset.card s = 2 ^ (n - 1) := by
    rw [← hsplit.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
    simp
  have hsum : s.sum = 2 := by
    rw [← Matrix.trace_eq_sum_roots_charpoly, htrace]
  have hmem : ∀ μ ∈ s, μ = 0 ∨ μ = 2 := by
    intro μ hμ
    have hroot : A.charpoly.IsRoot μ := (mem_roots (Matrix.charpoly_monic A).ne_zero).1 hμ
    have hspec : μ ∈ spectrum ℂ A := Matrix.mem_spectrum_iff_isRoot_charpoly.2 hroot
    have hann : aeval A ((X - C 2) * X ^ (n - 1) : ℂ[X]) = 0 := by
      rw [map_mul, map_sub, map_pow, aeval_X, aeval_C, sub_mul,
        hmul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, sub_self]
    have h0 := spectrum.subset_polynomial_aeval A ((X - C 2) * X ^ (n - 1) : ℂ[X]) ⟨μ, hspec, rfl⟩
    rw [hann, spectrum.zero_eq, Set.mem_singleton_iff] at h0
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow, mul_eq_zero, pow_eq_zero_iff',
      sub_eq_zero] at h0
    tauto
  have hs : s = Multiset.replicate (s.count 0) 0 + Multiset.replicate (s.count 2) 2 := by
    rw [← Multiset.filter_eq', ← Multiset.filter_eq']
    conv_lhs => rw [← Multiset.filter_add_not (· = 0) s]
    congr 1
    refine Multiset.filter_congr fun μ hμ => ?_
    rcases hmem μ hμ with h | h <;> simp [h]
  have h2 : s.count 2 = 1 := by
    have := congrArg Multiset.sum hs
    rw [hsum] at this
    simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul] at this
    have h' : ((s.count 2 : ℕ) : ℂ) = 1 := by linear_combination (-1 / 2 : ℂ) * this
    exact_mod_cast h'
  have h0 : s.count 0 = 2 ^ (n - 1) - 1 := by
    have := congrArg Multiset.card hs
    rw [hcard] at this
    simp only [Multiset.card_add, Multiset.card_replicate, h2] at this
    omega
  rw [hsplit.eq_prod_roots_of_monic (Matrix.charpoly_monic A)]
  change (s.map fun x => X - C x).prod = _
  rw [hs, h0, h2]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.prod_add,
    Multiset.prod_replicate, map_zero, sub_zero, pow_one, map_ofNat]

/-- The characteristic polynomial of the adjacency matrix `A(D_n)` of the de Bruijn graph, with
integer entries, is `x^{2^{n-1}-1} (x - 2)` (p. 64): the eigenvalues of `A(D_n)` are `2`, once,
and `0`, with multiplicity `2^{n-1} - 1`. -/
@[enumerative_combinatorics "lem_5_6_p64_adj_charpoly"]
theorem charpoly_adjMatrix_deBruijnDigraph {n : ℕ} (hn : 1 ≤ n) :
    ((deBruijnDigraph n).adjMatrix (fun _ => (1 : ℤ))).charpoly =
      X ^ (2 ^ (n - 1) - 1) * (X - 2) := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  have hmap : ((deBruijnDigraph n).adjMatrix (fun _ => (1 : ℤ))).map (Int.castRingHom ℂ) =
      (deBruijnDigraph n).adjMatrix (fun _ => (1 : ℂ)) := by
    ext u v
    simp [FinDigraph.adjMatrix]
  rw [← Matrix.charpoly_map, hmap, charpoly_adjMatrix_deBruijnDigraph_complex hn]
  simp

/-- If every vertex has outdegree `d`, then `det(xI - L) = (-1)^p det((d - x) I - A)` over `ℤ`. -/
private lemma charpoly_lapMatrix_eq_comp_of_outdeg_eq {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (D : FinDigraph V E) {d : ℕ} (hd : ∀ u, D.outdeg u = d) :
    (D.lapMatrix ℤ).charpoly =
      C ((-1) ^ Fintype.card V) *
        (D.adjMatrix (fun _ => (1 : ℤ))).charpoly.comp (C (-1) * X + C (d : ℤ)) := by
  refine Polynomial.funext fun t => ?_
  rw [Matrix.eval_charpoly, eval_mul, eval_comp, Matrix.eval_charpoly,
    D.lapMatrix_eq_smul_one_sub_adjMatrix ℤ hd, eval_C]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [← Matrix.det_neg]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h
    simp
    ring
  · simp [h, Matrix.natCast_apply, Matrix.intCast_apply]

/-- Lemma 5.6.14 (p. 63): the characteristic polynomial of the Laplacian `L(D_n)` of the de
Bruijn graph, with integer entries, is `x (x - 2)^{2^{n-1}-1}`; that is, the eigenvalues of
`L(D_n)` are `0`, with multiplicity one, and `2`, with multiplicity `2^{n-1} - 1`. -/
@[enumerative_combinatorics "lem_5_6_14"]
theorem charpoly_lapMatrix_deBruijnDigraph {n : ℕ} (hn : 1 ≤ n) :
    ((deBruijnDigraph n).lapMatrix ℤ).charpoly = X * (X - 2) ^ (2 ^ (n - 1) - 1) := by
  have hN : Fintype.card (Fin (n - 1) → Bool) = (2 ^ (n - 1) - 1) + 1 := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have := Nat.one_le_two_pow (n := n - 1)
    omega
  have hchar := charpoly_lapMatrix_eq_comp_of_outdeg_eq (deBruijnDigraph n)
    (outdeg_deBruijnDigraph hn)
  rw [hchar, charpoly_adjMatrix_deBruijnDigraph hn, hN]
  have hC : (C ((2 : ℕ) : ℤ) : ℤ[X]) = 2 := by simp
  simp only [mul_comp, pow_comp, X_comp, sub_comp, ofNat_comp, hC, C_neg, C_1, C_pow]
  have key : ((-1 : ℤ[X])) ^ (2 ^ (n - 1) - 1) * (-1 * X + 2) ^ (2 ^ (n - 1) - 1) =
      (X - 2) ^ (2 ^ (n - 1) - 1) := by
    rw [← mul_pow]
    congr 1
    ring
  linear_combination X * key

/-- The complex eigenvalues of `L(D_n)`: `0` once and `2` with multiplicity `2^{n-1} - 1`. -/
private lemma complexEigenvalues_lapMatrix_deBruijnDigraph {n : ℕ} (hn : 1 ≤ n) :
    complexEigenvalues ((deBruijnDigraph n).lapMatrix ℂ) =
      0 ::ₘ Multiset.replicate (2 ^ (n - 1) - 1) 2 := by
  have hmap : ((deBruijnDigraph n).lapMatrix ℤ).map (Int.castRingHom ℂ) =
      (deBruijnDigraph n).lapMatrix ℂ := by
    ext u v
    simp only [FinDigraph.lapMatrix, Matrix.map_apply]
    split_ifs <;> simp
  unfold complexEigenvalues
  rw [← hmap, Matrix.charpoly_map, charpoly_lapMatrix_deBruijnDigraph hn]
  have h2 : (X - 2 : ℂ[X]) = X - C 2 := by rw [map_ofNat]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X,
    Polynomial.map_ofNat]
  rw [h2, roots_mul (mul_ne_zero X_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero 2))), roots_X,
    roots_pow, roots_X_sub_C]
  simp [Multiset.nsmul_singleton]

/-- Corollary 5.6.15, first sentence (p. 65): the number `B₀(n)` of binary de Bruijn sequences
of degree `n` beginning with `n` zeros is `2^{2^{n-1}-n}`. -/
@[enumerative_combinatorics "cor_5_6_15a"]
theorem numDeBruijnZero_eq_two_pow {n : ℕ} (hn : 1 ≤ n) :
    numDeBruijnZero n = 2 ^ (2 ^ (n - 1) - n) := by
  rw [numDeBruijnZero_eq_numEulerianTours hn]
  have h := FinDigraph.numEulerianTours_eq_prod_complexEigenvalues_mul
    (connected_deBruijnDigraph hn) (isBalanced_deBruijnDigraph hn) (fun _ => false)
  rw [complexEigenvalues_lapMatrix_deBruijnDigraph hn, Multiset.erase_cons_head,
    Multiset.prod_replicate] at h
  simp only [outdeg_deBruijnDigraph hn, Nat.reduceSub, Nat.factorial_one, Nat.cast_one,
    prod_const_one, mul_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  have hle : n - 1 ≤ 2 ^ (n - 1) - 1 := by
    have := Nat.lt_two_pow_self (n := n - 1)
    omega
  have hexp : 2 ^ (n - 1) - n = (2 ^ (n - 1) - 1) - (n - 1) := by omega
  rw [hexp]
  have h' : ((deBruijnDigraph n).numEulerianTours (fun _ => false) : ℂ) * 2 ^ (n - 1) =
      2 ^ (2 ^ (n - 1) - 1) := by
    rw [h]
    field_simp
    push_cast
    ring
  have h'' : (deBruijnDigraph n).numEulerianTours (fun _ => false) * 2 ^ (n - 1) =
      2 ^ (2 ^ (n - 1) - 1) := by exact_mod_cast h'
  rw [← Nat.pow_sub_mul_pow 2 hle] at h''
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h''

/-- The Eulerian tours of a finite digraph are counted by the sum over edges `e` of the
number `ε(D, e)` of Eulerian tours beginning with `e`. -/
theorem FinDigraph.ncard_isEulerianTour_eq_sum {V E : Type*} [Fintype E] [Inhabited E]
    (D : FinDigraph V E) :
    {l : List E | D.IsEulerianTour l}.ncard = ∑ e, D.numEulerianTours e := by
  classical
  -- The Eulerian tours of a finite digraph form a finite set.
  have hfin : {l : List E | D.IsEulerianTour l}.Finite :=
    (List.finite_length_le E (Fintype.card E)).subset fun l hl => by
      obtain ⟨⟨_, hnd, _⟩, _⟩ := hl
      exact hnd.length_le_card
  rw [Set.ncard_eq_toFinset_card _ hfin,
    card_eq_sum_card_fiberwise (f := fun l => l.head?.getD default) (t := univ)
      (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun e _ => ?_
  rw [FinDigraph.numEulerianTours, ← Set.ncard_coe_finset]
  congr 1
  ext l
  simp only [coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hl, he⟩ => ⟨hl, ?_⟩, fun ⟨hl, he⟩ => ⟨hl, by rw [he]; rfl⟩⟩
  obtain ⟨⟨hne, _⟩, _⟩ := hl
  rw [← he]
  cases l with
  | nil => exact absurd rfl hne
  | cons a l => rfl

/-- Corollary 5.6.15, second sentence (p. 65): the number `B(n)` of binary de Bruijn sequences
of degree `n` is `2^{2^{n-1}}`. -/
@[enumerative_combinatorics "cor_5_6_15b"]
theorem numDeBruijn_eq_two_pow {n : ℕ} (hn : 1 ≤ n) : numDeBruijn n = 2 ^ 2 ^ (n - 1) := by
  have hbij := bijOn_deBruijnWordOfTour hn
  rw [numDeBruijn, ← hbij.image_eq, hbij.injOn.ncard_image,
    FinDigraph.ncard_isEulerianTour_eq_sum,
    sum_congr rfl fun e _ => (deBruijnDigraph n).numEulerianTours_eq_numEulerianTours e
      (fun _ => false),
    sum_const, card_univ, ← numDeBruijnZero_eq_numEulerianTours hn, numDeBruijnZero_eq_two_pow hn,
    smul_eq_mul, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_add]
  congr 1
  have := Nat.lt_two_pow_self (n := n - 1)
  omega

end EnumerativeCombinatorics
