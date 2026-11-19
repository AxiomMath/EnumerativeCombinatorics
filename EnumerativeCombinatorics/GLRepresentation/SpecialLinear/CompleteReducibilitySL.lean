/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.GLRepresentation.SpecialLinear.DetShiftEquivalence
public import EnumerativeCombinatorics.GLRepresentation.SpecialLinear.RestrictSL

/-!
# Complete reducibility of the rational representations of `SL(n, ℂ)`

Theorem A2.5, fourth sentence, of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
p. 445: every rational representation `σ` of `SL(n, ℂ)` is a direct sum of irreducible
representations `φ^λ`, `ℓ(λ) ≤ n - 1`.

For `n ≥ 1` the proof extends `σ` to a rational representation `ρ` of `GL(n, ℂ)`. Let `ζ` be a
primitive `n`-th root of unity and `T = σ(ζ I)`, so `T^n = 1` and `T` is central. With the
projections `P_j = (1/n) ∑_k ζ^{-jk} T^k` onto the eigenspaces of `T` and
`M_β = ∑_j β^{-j} P_j`, put `ρ(A) = σ(β A) M_β` for any `β` with `β^n det A = 1`; this does not
depend on `β`. A matrix coefficient of `ρ` on the `ζ^j`-eigenspace is
`A ↦ β^{-j} f(σ(β A) v)`; averaging over the `n` admissible `β` and clearing denominators with
`det A` shows that it is a rational function of `A` with a denominator that does not vanish on
`GL(n, ℂ)`. Theorem A2.4 (I) then decomposes `ρ`, Theorem A2.4 (V) and (IV) identify the
summands on `SL(n, ℂ)` with restrictions of the `φ^κ`, `ℓ(κ) ≤ n`, Theorem A2.5 (a) gives their
irreducibility, and Theorem A2.5 (c) replaces a `φ^κ` with `ℓ(κ) = n` by
`φ^{(κ_1 - κ_n, …, κ_{n-1} - κ_n, 0)}`. For `n = 0` the trivial representation extends `σ`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPolynomial Finset

section

section

variable {n : ℕ}

/-! ### Periodic sums and sums of roots of unity -/

/-- A product over `0 ≤ k < n` of an `n`-periodic function is invariant under a shift. -/
@[to_additive /-- A sum over `0 ≤ k < n` of an `n`-periodic function is invariant under a
shift. -/]
theorem prod_range_add_of_periodic {M : Type*} [CommMonoid M] [NeZero n] {g : ℕ → M}
    (hg : Function.Periodic g n) (l : ℕ) :
    ∏ k ∈ range n, g (k + l) = ∏ k ∈ range n, g k := by
  rw [← Fin.prod_univ_eq_prod_range (fun k : ℕ => g (k + l)) n,
    ← Fin.prod_univ_eq_prod_range g n]
  refine Fintype.prod_equiv (Equiv.addRight (Fin.ofNat n l)) _ _ fun k => ?_
  simp only [Equiv.coe_addRight, Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]
  exact (hg.map_mod_nat _).symm

/-- For `x^n = 1`, `∑_{k < n} x^k` is `n` if `x = 1` and `0` otherwise. -/
theorem sum_range_pow_of_pow_eq_one {x : ℂ} (hx : x ^ n = 1) :
    ∑ k ∈ range n, x ^ k = if x = 1 then (n : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · rw [geom_sum_eq h, hx, sub_self, zero_div]

/-! ### The eigenprojections of an operator of finite order -/

section Projections

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The projection `P_j = (1/n) ∑_{k < n} ζ^{-jk} T^k`; for `T^n = 1` and `ζ` a primitive `n`-th
root of unity it is the projection onto the `ζ^j`-eigenspace of `T`. -/
noncomputable def eigenProj (n : ℕ) (ζ : ℂ) (T : Module.End ℂ W) (j : ℕ) : Module.End ℂ W :=
  (n : ℂ)⁻¹ • ∑ k ∈ range n, (ζ ^ (j * k))⁻¹ • T ^ k

variable {ζ : ℂ} {T : Module.End ℂ W}

/-- For `T^n = 1` and `ζ` a primitive `n`-th root of unity, `T P_j = ζ^j P_j`. -/
theorem mul_eigenProj (hζ : IsPrimitiveRoot ζ n) (hT : T ^ n = 1) (j : ℕ) :
    T * eigenProj n ζ T j = ζ ^ j • eigenProj n ζ T j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eigenProj]
  have : NeZero n := ⟨hn.ne'⟩
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn.ne'
  have hjn : ζ ^ (j * n) = 1 := by rw [pow_mul', hζ.pow_eq_one, one_pow]
  have hper : Function.Periodic (fun k => (ζ ^ (j * k))⁻¹ • T ^ k) n := by
    intro k
    simp only [mul_add, pow_add, hjn, hT, mul_one]
  unfold eigenProj
  rw [mul_smul_comm, smul_comm (ζ ^ j) ((n : ℂ)⁻¹)]
  congr 1
  conv_rhs => rw [← sum_range_add_of_periodic hper 1]
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, smul_smul, ← pow_succ']
  congr 1
  rw [mul_add, mul_one, pow_add, mul_inv, ← mul_assoc, mul_comm (ζ ^ j), mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hζ0), mul_one]

/-- For `T^n = 1` and `ζ` a primitive `n`-th root of unity, `T^k P_j = ζ^{jk} P_j`. -/
theorem pow_mul_eigenProj (hζ : IsPrimitiveRoot ζ n) (hT : T ^ n = 1) (j k : ℕ) :
    T ^ k * eigenProj n ζ T j = ζ ^ (j * k) • eigenProj n ζ T j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, mul_eigenProj hζ hT, smul_smul, mul_add, mul_one,
      pow_add, mul_comm]

/-- For `ζ` a primitive `n`-th root of unity and `n > 0`, `∑_{j < n} P_j = 1`. -/
theorem sum_eigenProj (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) :
    ∑ j ∈ range n, eigenProj n ζ T j = 1 := by
  unfold eigenProj
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have h : ∀ k ∈ range n, ∑ j ∈ range n, (ζ ^ (j * k))⁻¹ = if k = 0 then (n : ℂ) else 0 := by
    intro k hk
    have e : ∀ j, (ζ ^ (j * k))⁻¹ = ((ζ ^ k)⁻¹) ^ j := fun j => by
      rw [inv_pow, ← pow_mul, mul_comm]
    simp_rw [e]
    have hx : ((ζ ^ k)⁻¹) ^ n = 1 := by
      rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, inv_one]
    have hk' : (ζ ^ k)⁻¹ = 1 ↔ k = 0 := by
      rw [inv_eq_one, hζ.pow_eq_one_iff_dvd]
      exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h (mem_range.1 hk), fun h => h ▸ dvd_zero n⟩
    rw [sum_range_pow_of_pow_eq_one hx]
    simp only [hk']
  rw [Finset.sum_congr rfl fun k hk => by rw [h k hk]]
  simp [ite_smul, Finset.sum_ite_eq', hn.ne']

/-- For `T^n = 1`, `ζ` a primitive `n`-th root of unity and `j, l < n`, `P_l P_j` is `P_j` if
`l = j` and `0` otherwise. -/
theorem eigenProj_mul_eigenProj (hζ : IsPrimitiveRoot ζ n) (hT : T ^ n = 1) {j l : ℕ} (hj : j < n)
    (hl : l < n) :
    eigenProj n ζ T l * eigenProj n ζ T j = if l = j then eigenProj n ζ T j else 0 := by
  have hn : 0 < n := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn.ne'
  conv_lhs => rw [eigenProj]
  rw [smul_mul_assoc, Finset.sum_mul]
  simp_rw [smul_mul_assoc, pow_mul_eigenProj hζ hT, smul_smul]
  rw [← Finset.sum_smul, smul_smul]
  have e : ∀ k, (ζ ^ (l * k))⁻¹ * ζ ^ (j * k) = (ζ ^ j * (ζ ^ l)⁻¹) ^ k := fun k => by
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  simp_rw [e]
  have hx : (ζ ^ j * (ζ ^ l)⁻¹) ^ n = 1 := by
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm j, mul_comm l, pow_mul, pow_mul,
      hζ.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
  rw [sum_range_pow_of_pow_eq_one hx]
  have hx1 : ζ ^ j * (ζ ^ l)⁻¹ = 1 ↔ l = j := by
    rw [mul_inv_eq_one₀ (pow_ne_zero _ hζ0)]
    exact ⟨fun h => (hζ.pow_inj hj hl h).symm, fun h => h ▸ rfl⟩
  by_cases hlj : l = j
  · subst hlj
    have : ζ ^ l * (ζ ^ l)⁻¹ = 1 := hx1.2 rfl
    simp [this, hn.ne']
  · have : ¬ζ ^ j * (ζ ^ l)⁻¹ = 1 := fun h => hlj (hx1.1 h)
    simp [this, hlj]

/-- Each `P_j` commutes with every operator commuting with `T`. -/
theorem commute_eigenProj {S : Module.End ℂ W} (h : Commute T S) (j : ℕ) :
    Commute (eigenProj n ζ T j) S :=
  ((Commute.sum_left _ _ _ fun k _ => (h.pow_left k).smul_left _)).smul_left _

/-- The operator `M_β = ∑_{j < n} β^{-j} P_j`, acting on the `ζ^j`-eigenspace of `T` by
`β^{-j}`. -/
noncomputable def eigenPowOp (n : ℕ) (ζ : ℂ) (T : Module.End ℂ W) (β : ℂ) : Module.End ℂ W :=
  ∑ j ∈ range n, (β ^ j)⁻¹ • eigenProj n ζ T j

/-- For `ζ` a primitive `n`-th root of unity and `n > 0`, `M_1 = 1`. -/
theorem eigenPowOp_one (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) : eigenPowOp n ζ T 1 = 1 := by
  simp [eigenPowOp, sum_eigenProj hζ hn]

/-- For `T^n = 1`, `ζ` a primitive `n`-th root of unity and `j < n`, `M_β P_j = β^{-j} P_j`. -/
theorem eigenPowOp_mul_eigenProj (hζ : IsPrimitiveRoot ζ n) (hT : T ^ n = 1) (β : ℂ) {j : ℕ}
    (hj : j < n) : eigenPowOp n ζ T β * eigenProj n ζ T j = (β ^ j)⁻¹ • eigenProj n ζ T j := by
  rw [eigenPowOp, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun l hl => by
    rw [smul_mul_assoc, eigenProj_mul_eigenProj hζ hT hj (mem_range.1 hl)]]
  simp [smul_ite, Finset.sum_ite_eq', hj]

/-- For `T^n = 1` and `ζ` a primitive `n`-th root of unity, `M_β M_{β'} = M_{β β'}`. -/
theorem eigenPowOp_mul (hζ : IsPrimitiveRoot ζ n) (hT : T ^ n = 1) (β β' : ℂ) :
    eigenPowOp n ζ T β * eigenPowOp n ζ T β' = eigenPowOp n ζ T (β * β') := by
  conv_lhs => arg 2; unfold eigenPowOp
  rw [Finset.mul_sum]
  conv_rhs => unfold eigenPowOp
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_smul_comm, eigenPowOp_mul_eigenProj hζ hT β (mem_range.1 hj), smul_smul, mul_pow, mul_inv,
    mul_comm]

/-- For `T^n = 1` and `ζ` a primitive `n`-th root of unity, `T^l M_{ζ^l β} = M_β`. -/
theorem pow_mul_eigenPowOp (hζ : IsPrimitiveRoot ζ n) (hT : T ^ n = 1) (l : ℕ) (β : ℂ) :
    T ^ l * eigenPowOp n ζ T (ζ ^ l * β) = eigenPowOp n ζ T β := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eigenPowOp]
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn.ne'
  rw [eigenPowOp, Finset.mul_sum, eigenPowOp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, pow_mul_eigenProj hζ hT, smul_smul]
  congr 1
  rw [mul_pow, ← pow_mul, mul_inv, mul_comm l j, mul_comm, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hζ0), one_mul]

/-- Each `M_β` commutes with every operator commuting with `T`. -/
theorem commute_eigenPowOp {S : Module.End ℂ W} (h : Commute T S) (β : ℂ) :
    Commute (eigenPowOp n ζ T β) S :=
  Commute.sum_left _ _ _ fun j _ => (commute_eigenProj h j).smul_left _

end Projections

/-! ### Rational functions on `GL(n, ℂ)` -/

/-- A function `c` on `GL(n, ℂ)` is rational: `c = p/q` for polynomials `p`, `q` in the matrix
entries, with `q` nonvanishing on `GL(n, ℂ)`. -/
def RatOnGL (c : GL (Fin n) ℂ → ℂ) : Prop :=
  ∃ p q : MvPolynomial (Fin n × Fin n) ℂ, ∀ g : GL (Fin n) ℂ,
    MvPolynomial.eval (glEntries g) q ≠ 0 ∧
      c g * MvPolynomial.eval (glEntries g) q = MvPolynomial.eval (glEntries g) p

/-- A finite sum of rational functions on `GL(n, ℂ)` is rational. -/
theorem ratOnGL_sum {ι : Type*} (s : Finset ι) {c : ι → GL (Fin n) ℂ → ℂ}
    (hc : ∀ i ∈ s, RatOnGL (c i)) : RatOnGL fun g => ∑ i ∈ s, c i g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, fun g => by simp⟩
  | insert a s ha ih =>
    obtain ⟨p, q, hpq⟩ := hc a (mem_insert_self a s)
    obtain ⟨p', q', hpq'⟩ := ih fun i hi => hc i (mem_insert_of_mem hi)
    refine ⟨p * q' + p' * q, q * q', fun g => ⟨?_, ?_⟩⟩
    · simp only [map_mul]
      exact mul_ne_zero (hpq g).1 (hpq' g).1
    · simp only [sum_insert ha, map_mul, map_add]
      rw [← (hpq g).2, ← (hpq' g).2]
      ring

/-- The polynomial `t ↦ p((c t) x)` in an auxiliary variable `t`, with coefficients polynomials
in the matrix entries `x`. -/
noncomputable def liftPoly (c : ℂ) (p : MvPolynomial (Fin n × Fin n) ℂ) :
    Polynomial (MvPolynomial (Fin n × Fin n) ℂ) :=
  MvPolynomial.aeval (fun ij => Polynomial.C (MvPolynomial.C c * X ij) * Polynomial.X) p

/-- Evaluating `liftPoly c p` at `t` with the entries `x` gives `p((c t) x)`. -/
theorem eval₂_liftPoly (c t : ℂ) (x : Fin n × Fin n → ℂ) (p : MvPolynomial (Fin n × Fin n) ℂ) :
    (liftPoly c p).eval₂ (MvPolynomial.eval x) t = MvPolynomial.eval ((c * t) • x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [liftPoly, Polynomial.eval₂_C]
  | add p q hp hq => simp only [liftPoly, map_add, Polynomial.eval₂_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p ij hp =>
    simp only [liftPoly, map_mul, Polynomial.eval₂_mul, aeval_X, Polynomial.eval₂_C,
      Polynomial.eval₂_X] at hp ⊢
    rw [hp]
    simp only [eval_X, eval_C, Pi.smul_apply, smul_eq_mul]
    ring

/-- Averaging a polynomial in `t` over the `n` roots `ζ^l β` of `t^n = 1/D(x)`: only the powers
`t^{nk}` survive, and they are powers of `1/D(x)`. -/
theorem exists_sum_eval₂_mul_pow_eq {ι : Type*} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (S : Polynomial (MvPolynomial ι ℂ)) (D : MvPolynomial ι ℂ) :
    ∃ (N : ℕ) (P : MvPolynomial ι ℂ), ∀ (x : ι → ℂ) (β : ℂ),
      β ^ n * MvPolynomial.eval x D = 1 →
        (∑ l ∈ range n, S.eval₂ (MvPolynomial.eval x) (ζ ^ l * β)) *
          MvPolynomial.eval x D ^ N = MvPolynomial.eval x P := by
  classical
  refine ⟨S.natDegree, ∑ e ∈ range (S.natDegree + 1),
    if n ∣ e then MvPolynomial.C (n : ℂ) * S.coeff e * D ^ (S.natDegree - e / n) else 0,
    fun x β hβ => ?_⟩
  simp_rw [Polynomial.eval₂_eq_sum_range]
  rw [Finset.sum_comm, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hsum : ∑ l ∈ range n, (MvPolynomial.eval x) (S.coeff e) * (ζ ^ l * β) ^ e =
      (MvPolynomial.eval x) (S.coeff e) * β ^ e * ∑ l ∈ range n, (ζ ^ e) ^ l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm l e]
    ring
  have hx : (ζ ^ e) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [hsum, sum_range_pow_of_pow_eq_one hx]
  by_cases hd : n ∣ e
  · obtain ⟨m, rfl⟩ := hd
    have hm : m ≤ S.natDegree := by
      have := mem_range.1 he
      nlinarith
    rw [if_pos ((hζ.pow_eq_one_iff_dvd _).2 (dvd_mul_right n m)), if_pos (dvd_mul_right n m),
      Nat.mul_div_cancel_left m hn]
    simp only [map_mul, map_pow, eval_C]
    rw [← Nat.sub_add_cancel hm, pow_add, pow_mul, Nat.sub_add_cancel hm]
    calc MvPolynomial.eval x (S.coeff (n * m)) * (β ^ n) ^ m * (n : ℂ) *
          (MvPolynomial.eval x D ^ (S.natDegree - m) * MvPolynomial.eval x D ^ m)
        = (n : ℂ) * MvPolynomial.eval x (S.coeff (n * m)) *
            MvPolynomial.eval x D ^ (S.natDegree - m) * (β ^ n * MvPolynomial.eval x D) ^ m := by
          ring
      _ = _ := by rw [hβ, one_pow, mul_one]
  · rw [if_neg (fun h => hd ((hζ.pow_eq_one_iff_dvd _).1 h)), if_neg hd]
    simp

/-! ### Scalar multiples landing in `SL(n, ℂ)` -/

/-- `γ A ∈ SL(n, ℂ)` for `A ∈ GL(n, ℂ)` and `γ^n det A = 1`. -/
def smulSL (γ : ℂ) (A : GL (Fin n) ℂ) (h : γ ^ n * (A : Matrix (Fin n) (Fin n) ℂ).det = 1) :
    Matrix.SpecialLinearGroup (Fin n) ℂ :=
  ⟨γ • (A : Matrix (Fin n) (Fin n) ℂ), by rw [Matrix.det_smul, Fintype.card_fin, h]⟩

/-- The underlying matrix of `smulSL γ A h` is `γ A`. -/
@[simp]
theorem coe_smulSL (γ : ℂ) (A : GL (Fin n) ℂ)
    (h : γ ^ n * (A : Matrix (Fin n) (Fin n) ℂ).det = 1) :
    ((smulSL γ A h : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      γ • (A : Matrix (Fin n) (Fin n) ℂ) :=
  rfl

/-- The entries of `smulSL γ A h` are `γ` times those of `A`. -/
theorem slEntries_smulSL (γ : ℂ) (A : GL (Fin n) ℂ)
    (h : γ ^ n * (A : Matrix (Fin n) (Fin n) ℂ).det = 1) :
    slEntries (smulSL γ A h) = γ • glEntries A :=
  rfl

/-- The determinant as a polynomial in the matrix entries. -/
noncomputable def detPoly (n : ℕ) : MvPolynomial (Fin n × Fin n) ℂ :=
  (Matrix.of fun i j => X (i, j)).det

/-- Evaluating `detPoly n` at the entries of `A` gives `det A`. -/
theorem eval_detPoly (A : GL (Fin n) ℂ) :
    MvPolynomial.eval (glEntries A) (detPoly n) = (A : Matrix (Fin n) (Fin n) ℂ).det := by
  rw [detPoly, RingHom.map_det]
  congr 1
  ext i j
  simp [glEntries]

/-! ### Rationality of a matrix coefficient defined through an `n`-th root -/

/-- If `F` is a rational function on `SL(n, ℂ)` and `c(A) = γ^{-j} F(γ A)` for every `γ` with
`γ^n det A = 1`, then `c` is a rational function on `GL(n, ℂ)`. -/
theorem ratOnGL_of_detInvRoot (hn : 0 < n) {F : Matrix.SpecialLinearGroup (Fin n) ℂ → ℂ}
    (hF : ∃ p q : MvPolynomial (Fin n × Fin n) ℂ, ∀ B : Matrix.SpecialLinearGroup (Fin n) ℂ,
      MvPolynomial.eval (slEntries B) q ≠ 0 ∧
        F B * MvPolynomial.eval (slEntries B) q = MvPolynomial.eval (slEntries B) p)
    (j : ℕ) {c : GL (Fin n) ℂ → ℂ}
    (hc : ∀ (A : GL (Fin n) ℂ) (γ : ℂ) (h : γ ^ n * (A : Matrix (Fin n) (Fin n) ℂ).det = 1),
      c A = (γ ^ j)⁻¹ * F (smulSL γ A h)) :
    RatOnGL c := by
  have : NeZero n := ⟨hn.ne'⟩
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  obtain ⟨p, q, hpq⟩ := hF
  set S1 := ∏ k ∈ range n, liftPoly (ζ ^ k) q with hS1
  set S2 := Polynomial.X ^ ((n - 1) * j) * liftPoly 1 p *
    ∏ k ∈ (range n).erase 0, liftPoly (ζ ^ k) q with hS2
  obtain ⟨N1, P1, h1⟩ := exists_sum_eval₂_mul_pow_eq hζ hn S1 (detPoly n)
  obtain ⟨N2, P2, h2⟩ := exists_sum_eval₂_mul_pow_eq hζ hn S2 (detPoly n)
  refine ⟨detPoly n ^ j * P2 * detPoly n ^ N1, P1 * detPoly n ^ N2, fun A => ?_⟩
  set x := glEntries A
  set d := (A : Matrix (Fin n) (Fin n) ℂ).det
  have hd0 : d ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero A
  have hdx : MvPolynomial.eval x (detPoly n) = d := eval_detPoly A
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq d⁻¹ hn
  have hβd : β ^ n * d = 1 := by rw [hβ, inv_mul_cancel₀ hd0]
  have hadm : ∀ l, (ζ ^ l * β) ^ n * d = 1 := fun l => by
    rw [mul_pow, ← pow_mul, mul_comm l n, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hβd]
  set Q := ∏ k ∈ range n, MvPolynomial.eval ((ζ ^ k * β) • x) q with hQ
  have hper : Function.Periodic (fun k => MvPolynomial.eval ((ζ ^ k * β) • x) q) n := by
    intro k
    simp only [pow_add, hζ.pow_eq_one, mul_one]
  have hQl : ∀ l, ∏ k ∈ range n, MvPolynomial.eval ((ζ ^ k * (ζ ^ l * β)) • x) q = Q := by
    intro l
    rw [hQ, ← prod_range_add_of_periodic hper l]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [pow_add, mul_assoc]
  have hQ0 : Q ≠ 0 := by
    rw [hQ, Finset.prod_ne_zero_iff]
    intro k _
    have := (hpq (smulSL (ζ ^ k * β) A (hadm k))).1
    rwa [slEntries_smulSL] at this
  have hS1e : ∀ l, S1.eval₂ (MvPolynomial.eval x) (ζ ^ l * β) = Q := by
    intro l
    rw [hS1, Polynomial.eval₂_finsetProd]
    simp_rw [eval₂_liftPoly]
    exact hQl l
  have hS2e : ∀ l, c A * Q = d ^ j * S2.eval₂ (MvPolynomial.eval x) (ζ ^ l * β) := by
    intro l
    have hγd := hadm l
    have hγ0 : ζ ^ l * β ≠ 0 := by
      rintro h0
      rw [h0, zero_pow hn.ne', zero_mul] at hγd
      exact zero_ne_one hγd
    rw [hS2, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_finsetProd]
    simp_rw [eval₂_liftPoly, one_mul]
    rw [← hQl l, ← Finset.mul_prod_erase (range n) _ (mem_range.2 hn)]
    simp only [pow_zero, one_mul]
    rw [show (ζ ^ l * β) • x = slEntries (smulSL _ A hγd) from rfl, hc A _ hγd]
    have hpqB := (hpq (smulSL _ A hγd)).2
    have hinv : ((ζ ^ l * β) ^ j)⁻¹ = d ^ j * (ζ ^ l * β) ^ ((n - 1) * j) := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ hγ0)]
      calc d ^ j * (ζ ^ l * β) ^ ((n - 1) * j) * (ζ ^ l * β) ^ j
          = ((ζ ^ l * β) ^ n * d) ^ j := by
            rw [mul_assoc, ← pow_add, mul_pow, ← pow_mul, show (n - 1) * j + j = n * j by
              rcases n with _ | n
              · omega
              · simp [Nat.succ_mul]]
            ring
        _ = 1 := by rw [hγd, one_pow]
    rw [hinv, ← hpqB]
    ring
  have e1 : (n : ℂ) * Q * d ^ N1 = MvPolynomial.eval x P1 := by
    rw [← h1 x β (by rw [hdx]; exact hβd), hdx, Finset.sum_congr rfl fun l _ => hS1e l,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e2 : (n : ℂ) * c A * Q * d ^ N2 = d ^ j * MvPolynomial.eval x P2 := by
    rw [← h2 x β (by rw [hdx]; exact hβd), hdx, ← mul_assoc, Finset.mul_sum,
      Finset.sum_congr rfl fun l _ => (hS2e l).symm, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  refine ⟨?_, ?_⟩
  · simp only [map_mul, map_pow, hdx]
    rw [← e1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hQ0) (pow_ne_zero _ hd0)) (pow_ne_zero _ hd0)
  · simp only [map_mul, map_pow, hdx]
    linear_combination (-(c A * d ^ N2)) * e1 + d ^ N1 * e2

/-! ### Extending `σ` to `GL(n, ℂ)` -/

section Extension

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The primitive `n`-th root of unity `ζ = e^{2πi/n}`. -/
noncomputable def primitiveRootExp (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

/-- For `0 < n`, `primitiveRootExp n` is a primitive `n`-th root of unity. -/
theorem isPrimitiveRoot_primitiveRootExp (hn : 0 < n) : IsPrimitiveRoot (primitiveRootExp n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

/-- `ζ^n = 1`. -/
theorem primitiveRootExp_pow : primitiveRootExp n ^ n = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (isPrimitiveRoot_primitiveRootExp hn).pow_eq_one

/-- The central element `ζ I` of `SL(n, ℂ)`. -/
noncomputable def centralSL (n : ℕ) : Matrix.SpecialLinearGroup (Fin n) ℂ :=
  smulSL (primitiveRootExp n) 1 (by simp [primitiveRootExp_pow])

/-- `ζ I` commutes with every element of `SL(n, ℂ)`. -/
theorem centralSL_mul_comm (B : Matrix.SpecialLinearGroup (Fin n) ℂ) :
    centralSL n * B = B * centralSL n := by
  ext : 1
  simp [centralSL, Matrix.SpecialLinearGroup.coe_mul]

/-- The underlying matrix of `(ζ I)^l` is `ζ^l I`. -/
theorem centralSL_pow (l : ℕ) :
    ((centralSL n ^ l : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      primitiveRootExp n ^ l • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [Matrix.SpecialLinearGroup.coe_pow]
  simp [centralSL, smul_pow]

/-- `(ζ^l β) A = (ζ I)^l (β A)` in `SL(n, ℂ)`. -/
theorem smulSL_primitiveRootExp_pow_mul (l : ℕ) (β : ℂ) (A : GL (Fin n) ℂ)
    (h : β ^ n * (A : Matrix (Fin n) (Fin n) ℂ).det = 1)
    (h' : (primitiveRootExp n ^ l * β) ^ n * (A : Matrix (Fin n) (Fin n) ℂ).det = 1) :
    smulSL (primitiveRootExp n ^ l * β) A h' = centralSL n ^ l * smulSL β A h := by
  ext : 1
  rw [Matrix.SpecialLinearGroup.coe_mul, centralSL_pow]
  simp
  ring

/-- The central operator `T = σ(ζ I)`. -/
noncomputable def centralOp (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) W) :
    Module.End ℂ W :=
  σ (centralSL n)

/-- `T^n = 1` for `T = σ(ζ I)`. -/
theorem centralOp_pow (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) W) :
    centralOp σ ^ n = 1 := by
  rw [centralOp, ← map_pow]
  have : centralSL n ^ n = 1 := by
    ext : 1
    rw [centralSL_pow, primitiveRootExp_pow, one_smul, Matrix.SpecialLinearGroup.coe_one]
  rw [this, map_one]

/-- `T = σ(ζ I)` commutes with every `σ(B)`. -/
theorem commute_centralOp (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) W)
    (B : Matrix.SpecialLinearGroup (Fin n) ℂ) : Commute (centralOp σ) (σ B) := by
  rw [Commute, SemiconjBy, centralOp, ← map_mul, ← map_mul, centralSL_mul_comm]

/-- An `n`-th root of `1 / det A`. -/
noncomputable def detInvRoot (hn : 0 < n) (A : GL (Fin n) ℂ) : ℂ :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq ((A : Matrix (Fin n) (Fin n) ℂ).det)⁻¹ hn)

/-- The chosen root `β = detInvRoot hn A` satisfies `β^n det A = 1`. -/
theorem detInvRoot_spec (hn : 0 < n) (A : GL (Fin n) ℂ) :
    detInvRoot hn A ^ n * (A : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
  rw [detInvRoot, Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq _ hn),
    inv_mul_cancel₀ (Matrix.GeneralLinearGroup.det_ne_zero A)]

/-- The operator `ρ(A) = σ(β A) M_β`, `β` the chosen root of `β^n det A = 1`. -/
noncomputable def glExtFun (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) W)
    (hn : 0 < n) (A : GL (Fin n) ℂ) : Module.End ℂ W :=
  σ (smulSL (detInvRoot hn A) A (detInvRoot_spec hn A)) *
    eigenPowOp n (primitiveRootExp n) (centralOp σ) (detInvRoot hn A)

/-- `ρ(A) = σ(γ A) M_γ` for every `γ` with `γ^n det A = 1`. -/
theorem glExtFun_eq (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) W)
    (hn : 0 < n) (A : GL (Fin n) ℂ) (γ : ℂ)
    (h : γ ^ n * (A : Matrix (Fin n) (Fin n) ℂ).det = 1) :
    glExtFun σ hn A = σ (smulSL γ A h) * eigenPowOp n (primitiveRootExp n) (centralOp σ) γ := by
  have : NeZero n := ⟨hn.ne'⟩
  have hζ := isPrimitiveRoot_primitiveRootExp hn
  have hr := detInvRoot_spec hn A
  have hd0 := Matrix.GeneralLinearGroup.det_ne_zero A
  have hr0 : detInvRoot hn A ≠ 0 := by
    rintro h0
    rw [h0, zero_pow hn.ne', zero_mul] at hr
    exact zero_ne_one hr
  have hpow : (γ / detInvRoot hn A) ^ n = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hr0)]
    exact mul_right_cancel₀ hd0 (h.trans hr.symm)
  obtain ⟨l, -, hl⟩ := hζ.eq_pow_of_pow_eq_one hpow
  have hγ : γ = primitiveRootExp n ^ l * detInvRoot hn A := by rw [hl, div_mul_cancel₀ _ hr0]
  subst hγ
  rw [glExtFun, smulSL_primitiveRootExp_pow_mul l (detInvRoot hn A) A hr h, map_mul, map_pow,
    mul_assoc, ← centralOp, ← mul_assoc, ((commute_centralOp σ _).pow_left l).eq, mul_assoc,
    pow_mul_eigenPowOp hζ (centralOp_pow σ)]

/-- The extension `ρ` of `σ` to `GL(n, ℂ)`. -/
noncomputable def glExtRep (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) W)
    (hn : 0 < n) : Representation ℂ (GL (Fin n) ℂ) W where
  toFun := glExtFun σ hn
  map_one' := by
    have hζ := isPrimitiveRoot_primitiveRootExp hn
    rw [glExtFun_eq σ hn 1 1 (by simp), eigenPowOp_one hζ hn, mul_one]
    have : smulSL 1 (1 : GL (Fin n) ℂ) (by simp) = 1 := by ext : 1; simp
    rw [this, map_one]
  map_mul' A B := by
    have hζ := isPrimitiveRoot_primitiveRootExp hn
    have h : (detInvRoot hn A * detInvRoot hn B) ^ n * ((A * B : GL (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ).det = 1 := by
      rw [Units.val_mul, Matrix.det_mul, mul_pow]
      calc detInvRoot hn A ^ n * detInvRoot hn B ^ n * ((A : Matrix (Fin n) (Fin n) ℂ).det *
            (B : Matrix (Fin n) (Fin n) ℂ).det)
          = (detInvRoot hn A ^ n * (A : Matrix (Fin n) (Fin n) ℂ).det) *
              (detInvRoot hn B ^ n * (B : Matrix (Fin n) (Fin n) ℂ).det) := by ring
        _ = 1 := by rw [detInvRoot_spec, detInvRoot_spec, one_mul]
    have hs : smulSL (detInvRoot hn A * detInvRoot hn B) (A * B) h =
        smulSL (detInvRoot hn A) A (detInvRoot_spec hn A) *
          smulSL (detInvRoot hn B) B (detInvRoot_spec hn B) := by
      ext : 1
      simp [Matrix.SpecialLinearGroup.coe_mul]
      ring
    change glExtFun σ hn (A * B) = glExtFun σ hn A * glExtFun σ hn B
    rw [glExtFun_eq σ hn (A * B) _ h, hs, map_mul, ← eigenPowOp_mul hζ (centralOp_pow σ), glExtFun,
      glExtFun, mul_assoc, mul_assoc, ← mul_assoc (eigenPowOp _ _ _ _) (σ _),
      ((commute_eigenPowOp (commute_centralOp σ _) _).eq)]
    simp only [mul_assoc]

/-- The extension `glExtRep σ hn` restricts to `σ` on `SL(n, ℂ)`. -/
theorem glExtRep_toGL (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) W)
    (hn : 0 < n) (B : Matrix.SpecialLinearGroup (Fin n) ℂ) :
    glExtRep σ hn (Matrix.SpecialLinearGroup.toGL B) = σ B := by
  have hζ := isPrimitiveRoot_primitiveRootExp hn
  have h : (1 : ℂ) ^ n * ((Matrix.SpecialLinearGroup.toGL B : GL (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ).det = 1 := by
    rw [one_pow, one_mul, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, B.prop]
  change glExtFun σ hn _ = σ B
  rw [glExtFun_eq σ hn _ 1 h, eigenPowOp_one hζ hn, mul_one]
  congr 1
  ext : 1
  simp [Matrix.SpecialLinearGroup.coe_GL_coe_matrix]

/-- The extension `glExtRep σ hn` of `σ` is a rational representation of `GL(n, ℂ)`. -/
theorem isRationalRep_glExtRep {σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) W}
    (hσ : IsRationalRepSL σ) (hn : 0 < n) : IsRationalRep (glExtRep σ hn) := by
  have hζ := isPrimitiveRoot_primitiveRootExp hn
  intro w f
  have hw : w = ∑ j ∈ range n, eigenProj n (primitiveRootExp n) (centralOp σ) j w := by
    rw [← LinearMap.sum_apply, sum_eigenProj hζ hn, Module.End.one_apply]
  have hj : ∀ j ∈ range n,
      RatOnGL fun A =>
        f (glExtRep σ hn A (eigenProj n (primitiveRootExp n) (centralOp σ) j w)) := by
    intro j hj
    refine ratOnGL_of_detInvRoot hn (hσ (eigenProj n (primitiveRootExp n) (centralOp σ) j w) f) j
      fun A γ h => ?_
    change f (glExtFun σ hn A _) = _
    rw [glExtFun_eq σ hn A γ h, Module.End.mul_apply, ← Module.End.mul_apply (eigenPowOp _ _ _ _),
      eigenPowOp_mul_eigenProj hζ (centralOp_pow σ) γ (mem_range.1 hj), LinearMap.smul_apply,
      map_smul, map_smul, smul_eq_mul]
  obtain ⟨p, q, hpq⟩ := ratOnGL_sum (range n) hj
  refine ⟨p, q, fun g => ?_⟩
  rw [hw, map_sum, map_sum]
  exact hpq g

/-- Every rational representation of `SL(n, ℂ)` is the restriction of a rational representation
of `GL(n, ℂ)` on the same space. -/
theorem exists_isRationalRep_restrict
    (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) W) (hσ : IsRationalRepSL σ) :
    ∃ ρ : Representation ℂ (GL (Fin n) ℂ) W, IsRationalRep ρ ∧
      ∀ B, ρ (Matrix.SpecialLinearGroup.toGL B) = σ B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Representation.trivial ℂ _ W, fun v f => ⟨C (f v), 1, fun g => by simp⟩,
      fun B => ?_⟩
    have hB : B = 1 := Subtype.ext (Matrix.ext fun i => Fin.elim0 i)
    rw [hB, map_one, map_one, map_one]
  · exact ⟨glExtRep σ hn, isRationalRep_glExtRep hσ hn, glExtRep_toGL σ hn⟩

end Extension

/-! ### The summands -/

section Summands

/-- The restriction to `SL(n, ℂ)` of an equivalence of representations of `GL(n, ℂ)`. -/
def restrictSLEquiv {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    {ρ : Representation ℂ (GL (Fin n) ℂ) E} {τ : Representation ℂ (GL (Fin n) ℂ) F}
    (e : ρ.Equiv τ) : (restrictSL ρ).Equiv (restrictSL τ) :=
  Representation.Equiv.mk'
    ⟨e.toLinearEquiv.toLinearMap, fun g => e.isIntertwining' (Matrix.SpecialLinearGroup.toGL g)⟩
    e.toLinearEquiv.symm e.toLinearEquiv.left_inv e.toLinearEquiv.right_inv

/-- The Young diagram `κ` with its first `c` columns removed. -/
noncomputable def dropCols (κ : YoungDiagram) (c : ℕ) : YoungDiagram where
  cells := κ.cells.preimage (fun ij : ℕ × ℕ => (ij.1, ij.2 + c)) (by
    intro a _ b _ hab
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at hab
    exact Prod.ext hab.1 hab.2)
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe] at ha ⊢
    exact κ.isLowerSet (show (b.1, b.2 + c) ≤ (a.1, a.2 + c) from
      ⟨hba.1, Nat.add_le_add_right hba.2 c⟩) ha

/-- `(i, j)` is a cell of `dropCols κ c` iff `(i, j + c)` is a cell of `κ`. -/
@[simp]
theorem mem_dropCols {κ : YoungDiagram} {c i j : ℕ} :
    (i, j) ∈ dropCols κ c ↔ (i, j + c) ∈ κ := by
  change (i, j) ∈ (dropCols κ c).cells ↔ (i, j + c) ∈ κ.cells
  simp [dropCols]

/-- Row `i` of `dropCols κ c` has length `κ_i - c`. -/
@[simp]
theorem rowLen_dropCols (κ : YoungDiagram) (c i : ℕ) :
    (dropCols κ c).rowLen i = κ.rowLen i - c := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_dropCols, YoungDiagram.mem_iff_lt_rowLen]
  omega

/-- Removing the first `κ_m` columns of `κ` leaves a diagram with at most `m` rows. -/
theorem colLen_dropCols_le (κ : YoungDiagram) (m : ℕ) :
    (dropCols κ (κ.rowLen m)).colLen 0 ≤ m := by
  by_contra h
  push Not at h
  have hmem : (m, 0) ∈ dropCols κ (κ.rowLen m) := YoungDiagram.mem_iff_lt_colLen.2 h
  rw [mem_dropCols, zero_add, YoungDiagram.mem_iff_lt_rowLen] at hmem
  exact lt_irrefl _ hmem

/-- An irreducible rational representation `τ` of `GL(n, ℂ)` restricts on `SL(n, ℂ)` to
an irreducible representation equivalent to some `φ^λ`, `ℓ(λ) ≤ n - 1`. -/
theorem isIrreducible_and_exists_equiv_restrictSL {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E]
    {τ : Representation ℂ (GL (Fin n) ℂ) E} (hτ : IsRationalRep τ) (hirr : τ.IsIrreducible)
    (π : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) E)
    (hπ : ∀ B, τ (Matrix.SpecialLinearGroup.toGL B) = π B) :
    π.IsIrreducible ∧
      ∃ (lam : YoungDiagram) (X : FDRep ℂ (GL (Fin n) ℂ)), lam.colLen 0 ≤ n - 1 ∧
        IsPolynomialRep X.ρ ∧ Representation.IsIrreducible X.ρ ∧
        charLaurent X.ρ = toLaurentMv n (schurPoly ℂ n lam) ∧
        Nonempty (π.Equiv (restrictSL X.ρ)) := by
  obtain ⟨m, ρ', hpoly, hirr', hdet, -⟩ :=
    exists_det_zpow_smul_polynomialRep hτ hirr
  have hπ' : π = restrictSL ρ' := by
    ext B : 1
    have hd : Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL B) = 1 := by
      ext
      simp
    rw [← hπ, hdet, hd, one_zpow, Units.val_one, one_smul]
    rfl
  subst hπ'
  obtain ⟨κ, hκ, hκchar⟩ :=
    irreducible_polynomialRep_classification.2.1 E ρ' hpoly hirr'
  refine ⟨isIrreducible_restrictSL κ hκ ρ' hpoly hirr' hκchar, ?_⟩
  rcases (by omega : κ.colLen 0 ≤ n - 1 ∨ κ.colLen 0 = n) with h | h
  · obtain ⟨X, hXp, hXi, hXc⟩ :=
      irreducible_polynomialRep_classification.{0}.1 κ hκ
    have e : Nonempty (ρ'.Equiv X.ρ) :=
      (nonempty_equiv_iff_charLaurent_eq
        (isRationalRep_of_isPolynomialRep hpoly)
        (isRationalRep_of_isPolynomialRep hXp)).2 (hκchar.trans hXc.symm)
    exact ⟨κ, X, h, hXp, hXi, hXc, ⟨restrictSLEquiv (Classical.choice e)⟩⟩
  · set κ' := dropCols κ (κ.rowLen (n - 1))
    have hκ' : κ'.colLen 0 ≤ n - 1 := colLen_dropCols_le κ (n - 1)
    obtain ⟨X, hXp, hXi, hXc⟩ :=
      (irreducible_polynomialRep_classification.{0} (n := n)).1 κ'
        (by omega)
    have hmu : ∀ i < n, κ'.rowLen i + κ.rowLen (n - 1) = κ.rowLen i := by
      intro i hi
      rw [rowLen_dropCols]
      have := κ.rowLen_anti i (n - 1) (by omega)
      omega
    exact ⟨κ', X, hκ', hXp, hXi, hXc,
      nonempty_equiv_restrictSL_of_colLen_eq κ κ' h hmu (by omega)
        ρ' X.ρ hpoly hXp hκchar hXc⟩

end Summands

end

variable {n : ℕ}

/-- Theorem A2.5, fourth sentence (p. 445): every polynomial (or rational) finite-dimensional
representation `σ` of `SL(n, ℂ)` is a direct sum of irreducible representations `φ^λ`,
`ℓ(λ) ≤ n - 1`: `σ` is the internal direct sum of finitely many irreducible subrepresentations,
each equivalent to the restriction to `SL(n, ℂ)` of an irreducible polynomial representation `X`
of `GL(n, ℂ)` with character `s_λ(x_1, …, x_n)` for some `ℓ(λ) ≤ n - 1`. Stated for rational
representations, which covers the polynomial ones (`isRationalRepSL_of_isPolynomialRepSL`).
(For `n = 0` the group is trivial and the statement holds as written.) -/
@[enumerative_combinatorics "thm_7A2_5d"]
theorem exists_isInternal_restrictSL {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) V)
    (hσ : IsRationalRepSL σ) :
    ∃ (m : ℕ) (U : Fin m → Subrepresentation σ),
      DirectSum.IsInternal (fun i => (U i).toSubmodule) ∧
      ∀ i, (U i).toRepresentation.IsIrreducible ∧
        ∃ (lam : YoungDiagram) (X : FDRep ℂ (GL (Fin n) ℂ)), lam.colLen 0 ≤ n - 1 ∧
          IsPolynomialRep X.ρ ∧ Representation.IsIrreducible X.ρ ∧
          charLaurent X.ρ = toLaurentMv n (schurPoly ℂ n lam) ∧
          Nonempty ((U i).toRepresentation.Equiv (restrictSL X.ρ)) := by
  obtain ⟨ρ, hρ, hres⟩ := exists_isRationalRep_restrict σ hσ
  obtain ⟨-, k, U, hirr, hint⟩ :=
    isCompletelyReducible_and_exists_isInternal_of_isRationalRep hρ
  let U' : Fin k → Subrepresentation σ := fun i =>
    ⟨(U i).toSubmodule, fun B v hv => by
      rw [← hres B]
      exact (U i).apply_mem_toSubmodule _ hv⟩
  refine ⟨k, U', hint, fun i => ?_⟩
  refine isIrreducible_and_exists_equiv_restrictSL
    (isRationalRep_toRepresentation hρ (U i)) (hirr i) (U' i).toRepresentation fun B => ?_
  ext v : 2
  simp only [Subrepresentation.toRepresentation]
  exact congrArg (· v) (hres B)

end

end EnumerativeCombinatorics
