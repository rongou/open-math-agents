import OMAStatements.S_mo_414931
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Proof for `mo-414931`: Quadratic Bohr Sets, Gauss Sums, and 4-Term Arithmetic Progressions

Source: https://mathoverflow.net/questions/414931

We prove `OMA.S_mo_414931.main` with explicit constant `c = 1 / 2744 = 1 / 14³` using Gowers's
quadratic Bohr sets `A_p = {n ∈ ZMod p : n² ∈ {0, 1, ..., M - 1}}` over odd primes `p ≥ 5`:
1. Additive character orthogonality and Fourier inversion on `ZMod p`.
2. Elementary squaring proofs of 1-variable and 2-variable quadratic Gauss sum bounds over `ZMod p`
   (`|S₁| = √p`, `|S₂| = p` for non-degenerate forms, `|S₂| ≤ p √p` for rank-1 forms).
3. Geometric-series and `sin(x) ≥ (2/π) x` bounds for the `ℓ¹` Fourier norm of intervals in
   `ZMod p`, bounded by `p (1 + log p)`.
4. Elementary iterated-square-root decay bounds `(2 + log p)³ / √p → 0`.
5. Asymptotic density `|A_p| / p → δ` (with `|A_p| ≤ δ p` eventually), Fourier pseudorandomness
   `sup_{ξ ≠ 0} |fourierCoeff p A_p ξ| ≤ (1 + log p) / √p → 0`, and the 4-AP lower bound
   `count4AP p A_p ≥ ((M / 14)³ / p) - O(p^(3/2) (2 + log p)²) = (c δ³ - o(1)) p²`.
-/

open Filter
open scoped Topology

namespace OMA.P_mo_414931

open OMA.S_mo_414931

/-! ### Section 1: Additive character `addChar` on `ZMod p` -/

private lemma addChar_zero (p : ℕ) : addChar p 0 = 1 := by
  simp [addChar]

private lemma addChar_eq_exp_nat (p : ℕ) [NeZero p] (m : ℕ) :
    addChar p (m : ZMod p) = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ)) := by
  unfold addChar
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hval : ((m : ZMod p).val : ℕ) = m % p := ZMod.val_natCast p m
  rw [hval]
  have hdiv : (m : ℂ) = ((m % p : ℕ) : ℂ) + (p : ℂ) * ((m / p : ℕ) : ℂ) := by
    have h := (Nat.mod_add_div m p).symm
    exact_mod_cast h
  have hdiff : 2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * ((m % p : ℕ) : ℂ) / (p : ℂ) +
      ((m / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hdiv]
    field_simp [hp]
  rw [hdiff, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma addChar_add (p : ℕ) [NeZero p] (x y : ZMod p) :
    addChar p (x + y) = addChar p x * addChar p y := by
  have hx : (x.val : ZMod p) = x := ZMod.natCast_zmod_val x
  have hy : (y.val : ZMod p) = y := ZMod.natCast_zmod_val y
  rw [← hx, ← hy, ← Nat.cast_add, addChar_eq_exp_nat, addChar_eq_exp_nat, addChar_eq_exp_nat,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma addChar_neg (p : ℕ) [NeZero p] (x : ZMod p) :
    addChar p (-x) = (addChar p x)⁻¹ := by
  have h : addChar p x * addChar p (-x) = 1 := by
    rw [← addChar_add, add_neg_cancel, addChar_zero]
  exact eq_inv_of_mul_eq_one_right h

private lemma addChar_sub (p : ℕ) [NeZero p] (x y : ZMod p) :
    addChar p (x - y) = addChar p x * (addChar p y)⁻¹ := by
  rw [sub_eq_add_neg, addChar_add, addChar_neg]

private lemma star_addChar (p : ℕ) [NeZero p] (x : ZMod p) :
    starRingEnd ℂ (addChar p x) = addChar p (-x) := by
  rw [addChar_neg]
  unfold addChar
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma norm_addChar (p : ℕ) (x : ZMod p) : ‖addChar p x‖ = 1 := by
  unfold addChar
  have harg : 2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ) =
      (((2 * Real.pi * (x.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma addChar_ne_one_of_ne_zero {p : ℕ} [NeZero p] {a : ZMod p} (ha : a ≠ 0) :
    addChar p a ≠ 1 := by
  unfold addChar
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hval_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha (by
    rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero]))
  have hval_lt : a.val < p := ZMod.val_lt a
  have hC : ((a.val : ℝ) / (p : ℝ) : ℂ) = (k : ℂ) := by
    have hmul : (2 * (Real.pi : ℂ) * Complex.I) * ((a.val : ℂ) / (p : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
      calc (2 * (Real.pi : ℂ) * Complex.I) * ((a.val : ℂ) / (p : ℂ))
          = 2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ) := by ring
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by ring
    have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hpi)) Complex.I_ne_zero
    have hEq := mul_left_cancel₀ hne hmul
    push_cast; exact hEq
  have hR : (a.val : ℝ) / (p : ℝ) = (k : ℝ) := by
    exact_mod_cast hC
  have hgt0 : (0 : ℝ) < (k : ℝ) := by
    rw [← hR]
    exact div_pos (Nat.cast_pos.mpr hval_pos) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p)))
  have hlt1 : (k : ℝ) < 1 := by
    rw [← hR, div_lt_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p)))]
    exact_mod_cast hval_lt
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hgt0
  have hk1 : k < (1 : ℤ) := by exact_mod_cast hlt1
  omega

private lemma sum_addChar_mul (p : ℕ) [NeZero p] (a : ZMod p) :
    ∑ x : ZMod p, addChar p (a * x) = if a = 0 then (p : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [addChar_zero, ZMod.card]
  · rw [if_neg ha]
    have hshift : addChar p a * ∑ x : ZMod p, addChar p (a * x) =
        ∑ x : ZMod p, addChar p (a * x) := by
      rw [Finset.mul_sum]
      have hterm : ∀ x : ZMod p, addChar p a * addChar p (a * x) = addChar p (a * (x + 1)) := by
        intro x
        rw [← addChar_add, mul_add, mul_one, add_comm]
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun y => addChar p (a * y))
    have hmul : (addChar p a - 1) * ∑ x : ZMod p, addChar p (a * x) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (addChar_ne_one_of_ne_zero ha))

private lemma indicator_eq_fourier {p : ℕ} [NeZero p] (I : Finset (ZMod p)) (m : ZMod p) :
    (if m ∈ I then (1 : ℂ) else 0) =
      (1 / (p : ℂ)) * ∑ k : ZMod p, (∑ y ∈ I, addChar p (-(k * y))) * addChar p (k * m) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hswap : ∑ k : ZMod p, (∑ y ∈ I, addChar p (-(k * y))) * addChar p (k * m) =
      ∑ y ∈ I, ∑ k : ZMod p, addChar p ((m - y) * k) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← addChar_add]
    congr 1
    ring
  rw [hswap]
  have hinner : ∀ y ∈ I, ∑ k : ZMod p, addChar p ((m - y) * k) =
      if y = m then (p : ℂ) else 0 := by
    intro y _
    rw [sum_addChar_mul]
    by_cases hym : y = m
    · subst hym; simp
    · have hne : m - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hym)
      simp [hym, hne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  split_ifs with hm
  · field_simp [hp]
  · simp

/-! ### Section 2: 1-variable and 2-variable quadratic Gauss sum bounds -/

private lemma norm_sq_sum_eq_double {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (‖∑ x : ι, f x‖ : ℂ) ^ 2 = ∑ x : ι, ∑ y : ι, f x * starRingEnd ℂ (f y) := by
  have h1 : (‖∑ x : ι, f x‖ : ℂ) ^ 2 = (∑ x : ι, f x) * starRingEnd ℂ (∑ y : ι, f y) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  rw [h1, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

private lemma norm_gauss1 {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {k : ZMod p} (hk : k ≠ 0)
    (ξ : ZMod p) :
    ‖∑ n : ZMod p, addChar p (k * n ^ 2 - ξ * n)‖ = Real.sqrt (p : ℝ) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  have hsq : (‖∑ n : ZMod p, addChar p (k * n ^ 2 - ξ * n)‖ : ℂ) ^ 2 = (p : ℂ) := by
    rw [norm_sq_sum_eq_double]
    have hreidx : ∑ n : ZMod p, ∑ m : ZMod p,
          addChar p (k * n ^ 2 - ξ * n) * starRingEnd ℂ (addChar p (k * m ^ 2 - ξ * m)) =
        ∑ h : ZMod p, addChar p (k * h ^ 2 - ξ * h) *
          ∑ m : ZMod p, addChar p ((2 * k * h) * m) := by
      have hshift : ∀ m : ZMod p,
          ∑ n : ZMod p, addChar p (k * n ^ 2 - ξ * n) *
            starRingEnd ℂ (addChar p (k * m ^ 2 - ξ * m)) =
          ∑ h : ZMod p, addChar p (k * h ^ 2 - ξ * h) * addChar p ((2 * k * h) * m) := by
        intro m
        rw [← Equiv.sum_comp (Equiv.addRight m) (fun n =>
          addChar p (k * n ^ 2 - ξ * n) * starRingEnd ℂ (addChar p (k * m ^ 2 - ξ * m)))]
        refine Finset.sum_congr rfl fun h _ => ?_
        change addChar p (k * (h + m) ^ 2 - ξ * (h + m)) *
          starRingEnd ℂ (addChar p (k * m ^ 2 - ξ * m)) = _
        simp only [star_addChar, ← addChar_add]
        congr 1
        ring
      rw [Finset.sum_comm]
      simp_rw [hshift]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
    rw [hreidx]
    have hterm : ∀ h : ZMod p,
        addChar p (k * h ^ 2 - ξ * h) * ∑ m : ZMod p, addChar p ((2 * k * h) * m) =
        if h = 0 then (p : ℂ) else 0 := by
      intro h
      rw [sum_addChar_mul]
      by_cases hh : h = 0
      · subst hh; simp [addChar_zero]
      · have hne : (2 * k * h : ZMod p) ≠ 0 := mul_ne_zero (mul_ne_zero h2 hk) hh
        simp [hh, hne]
    simp_rw [hterm]
    simp
  have hR : ‖∑ n : ZMod p, addChar p (k * n ^ 2 - ξ * n)‖ ^ 2 = (p : ℝ) := by
    exact_mod_cast hsq
  have hnn : 0 ≤ ‖∑ n : ZMod p, addChar p (k * n ^ 2 - ξ * n)‖ := norm_nonneg _
  rw [← hR, Real.sqrt_sq hnn]

private lemma norm_gauss2_nondeg {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {k₁ k₂ k₃ : ZMod p} (hdet : k₁ * k₃ - k₂ ^ 2 ≠ 0) :
    ‖∑ n : ZMod p, ∑ r : ZMod p, addChar p (k₁ * n ^ 2 + 2 * k₂ * n * r + k₃ * r ^ 2)‖ =
      (p : ℝ) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  let Q : ZMod p × ZMod p → ZMod p := fun x => k₁ * x.1 ^ 2 + 2 * k₂ * x.1 * x.2 + k₃ * x.2 ^ 2
  have hsum_eq : ∑ n : ZMod p, ∑ r : ZMod p,
      addChar p (k₁ * n ^ 2 + 2 * k₂ * n * r + k₃ * r ^ 2) =
      ∑ x : ZMod p × ZMod p, addChar p (Q x) :=
    (Fintype.sum_prod_type (fun x : ZMod p × ZMod p => addChar p (Q x))).symm
  rw [hsum_eq]
  have hsq : (‖∑ x : ZMod p × ZMod p, addChar p (Q x)‖ : ℂ) ^ 2 = (p : ℂ) ^ 2 := by
    rw [norm_sq_sum_eq_double]
    have hreidx : ∑ x : ZMod p × ZMod p, ∑ y : ZMod p × ZMod p,
          addChar p (Q x) * starRingEnd ℂ (addChar p (Q y)) =
        ∑ h : ZMod p × ZMod p, addChar p (Q h) *
          ((∑ m : ZMod p, addChar p ((2 * (k₁ * h.1 + k₂ * h.2)) * m)) *
           (∑ s : ZMod p, addChar p ((2 * (k₂ * h.1 + k₃ * h.2)) * s))) := by
      have hshift : ∀ y : ZMod p × ZMod p,
          ∑ x : ZMod p × ZMod p, addChar p (Q x) * starRingEnd ℂ (addChar p (Q y)) =
          ∑ h : ZMod p × ZMod p, addChar p (Q h) *
            (addChar p ((2 * (k₁ * h.1 + k₂ * h.2)) * y.1) *
             addChar p ((2 * (k₂ * h.1 + k₃ * h.2)) * y.2)) := by
        intro y
        rw [← Equiv.sum_comp (Equiv.addRight y) (fun x =>
          addChar p (Q x) * starRingEnd ℂ (addChar p (Q y)))]
        refine Finset.sum_congr rfl fun h _ => ?_
        change addChar p (Q (h + y)) * starRingEnd ℂ (addChar p (Q y)) = _
        simp only [star_addChar, ← addChar_add, Q, Prod.fst_add, Prod.snd_add]
        congr 1
        ring
      rw [Finset.sum_comm]
      simp_rw [hshift]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      congr 1
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hreidx]
    have hterm : ∀ h : ZMod p × ZMod p,
        addChar p (Q h) *
          ((∑ m : ZMod p, addChar p ((2 * (k₁ * h.1 + k₂ * h.2)) * m)) *
           (∑ s : ZMod p, addChar p ((2 * (k₂ * h.1 + k₃ * h.2)) * s))) =
        if h = (0, 0) then (p : ℂ) ^ 2 else 0 := by
      intro h
      rw [sum_addChar_mul, sum_addChar_mul]
      by_cases hh : h = (0, 0)
      · subst hh
        simp [Q, addChar_zero, sq]
      · rw [if_neg hh]
        have hnotboth : ¬(k₁ * h.1 + k₂ * h.2 = 0 ∧ k₂ * h.1 + k₃ * h.2 = 0) := by
          rintro ⟨he1, he2⟩
          have hh1 : (k₁ * k₃ - k₂ ^ 2) * h.1 = 0 := by
            calc (k₁ * k₃ - k₂ ^ 2) * h.1
                = k₃ * (k₁ * h.1 + k₂ * h.2) - k₂ * (k₂ * h.1 + k₃ * h.2) := by ring
              _ = 0 := by rw [he1, he2]; ring
          have hh2 : (k₁ * k₃ - k₂ ^ 2) * h.2 = 0 := by
            calc (k₁ * k₃ - k₂ ^ 2) * h.2
                = k₁ * (k₂ * h.1 + k₃ * h.2) - k₂ * (k₁ * h.1 + k₂ * h.2) := by ring
              _ = 0 := by rw [he1, he2]; ring
          have h10 : h.1 = 0 := (mul_eq_zero.mp hh1).resolve_left hdet
          have h20 : h.2 = 0 := (mul_eq_zero.mp hh2).resolve_left hdet
          exact hh (Prod.ext h10 h20)
        by_cases h1 : k₁ * h.1 + k₂ * h.2 = 0
        · have h2' : k₂ * h.1 + k₃ * h.2 ≠ 0 := fun h2e => hnotboth ⟨h1, h2e⟩
          have hne : (2 * (k₂ * h.1 + k₃ * h.2) : ZMod p) ≠ 0 := mul_ne_zero h2 h2'
          simp [hne]
        · have hne : (2 * (k₁ * h.1 + k₂ * h.2) : ZMod p) ≠ 0 := mul_ne_zero h2 h1
          simp [hne]
    simp_rw [hterm]
    simp
  have hR : ‖∑ x : ZMod p × ZMod p, addChar p (Q x)‖ ^ 2 = (p : ℝ) ^ 2 := by
    exact_mod_cast hsq
  have hnn : 0 ≤ ‖∑ x : ZMod p × ZMod p, addChar p (Q x)‖ := norm_nonneg _
  nlinarith [Nat.cast_nonneg (α := ℝ) p]

private lemma norm_gauss2_deg {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {k₁ k₂ k₃ : ZMod p} (hdet : k₁ * k₃ - k₂ ^ 2 = 0)
    (hne : k₁ ≠ 0 ∨ k₂ ≠ 0 ∨ k₃ ≠ 0) :
    ‖∑ n : ZMod p, ∑ r : ZMod p, addChar p (k₁ * n ^ 2 + 2 * k₂ * n * r + k₃ * r ^ 2)‖ =
      (p : ℝ) * Real.sqrt (p : ℝ) := by
  by_cases hk1 : k₁ = 0
  · subst hk1
    have hk2 : k₂ = 0 := by
      have : k₂ ^ 2 = 0 := by
        simpa using hdet
      exact sq_eq_zero_iff.mp this
    subst hk2
    have hk3 : k₃ ≠ 0 := by
      rcases hne with h | h | h
      · exact absurd rfl h
      · exact absurd rfl h
      · exact h
    have hsimp : ∑ n : ZMod p, ∑ r : ZMod p,
          addChar p (0 * n ^ 2 + 2 * 0 * n * r + k₃ * r ^ 2) =
        (p : ℂ) * ∑ r : ZMod p, addChar p (k₃ * r ^ 2 - 0 * r) := by
      simp [ZMod.card]
    rw [hsimp, norm_mul, Complex.norm_natCast, norm_gauss1 hp hk3 0]
  · have hk3 : k₃ = k₂ ^ 2 * k₁⁻¹ := by
      have h1 : k₁ * k₃ = k₂ ^ 2 := sub_eq_zero.mp hdet
      calc k₃ = k₁⁻¹ * (k₁ * k₃) := by rw [← mul_assoc, inv_mul_cancel₀ hk1, one_mul]
        _ = k₂ ^ 2 * k₁⁻¹ := by rw [h1, mul_comm]
    have hinner : ∀ r : ZMod p,
        ∑ n : ZMod p, addChar p (k₁ * n ^ 2 + 2 * k₂ * n * r + k₃ * r ^ 2) =
        ∑ m : ZMod p, addChar p (k₁ * m ^ 2 - 0 * m) := by
      intro r
      have hquad : ∀ n : ZMod p,
          k₁ * n ^ 2 + 2 * k₂ * n * r + k₃ * r ^ 2 =
          k₁ * (n + k₂ * k₁⁻¹ * r) ^ 2 - 0 * (n + k₂ * k₁⁻¹ * r) := by
        intro n
        rw [hk3]
        have hinv : k₁ * k₁⁻¹ = 1 := mul_inv_cancel₀ hk1
        calc k₁ * n ^ 2 + 2 * k₂ * n * r + k₂ ^ 2 * k₁⁻¹ * r ^ 2
            = k₁ * n ^ 2 + 2 * (k₁ * k₁⁻¹) * k₂ * n * r + (k₁ * k₁⁻¹) * k₂ ^ 2 * k₁⁻¹ * r ^ 2 := by
              rw [hinv]; ring
          _ = k₁ * (n + k₂ * k₁⁻¹ * r) ^ 2 - 0 * (n + k₂ * k₁⁻¹ * r) := by ring
      simp_rw [hquad]
      exact Equiv.sum_comp (Equiv.addRight (k₂ * k₁⁻¹ * r))
        (fun m => addChar p (k₁ * m ^ 2 - 0 * m))
    rw [Finset.sum_comm]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, norm_mul,
      Complex.norm_natCast, norm_gauss1 hp hk1 0]

/-! ### Section 3: Interval Fourier `ℓ¹` norm bound -/

private def zmodInterval (p M : ℕ) : Finset (ZMod p) :=
  (Finset.range M).image (fun m : ℕ => (m : ZMod p))

private lemma card_zmodInterval {p M : ℕ} (hM : M ≤ p) :
    (zmodInterval p M).card = M := by
  unfold zmodInterval
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range M
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    have ha' : a % p = a := Nat.mod_eq_of_lt (lt_of_lt_of_le ha hM)
    have hb' : b % p = b := Nat.mod_eq_of_lt (lt_of_lt_of_le hb hM)
    have hval := congrArg ZMod.val hab
    simp only [ZMod.val_natCast, ha', hb'] at hval
    exact hval

private lemma sum_zmodInterval_eq_range {p M : ℕ} (hM : M ≤ p) (f : ZMod p → ℂ) :
    ∑ y ∈ zmodInterval p M, f y = ∑ m ∈ Finset.range M, f (m : ZMod p) := by
  unfold zmodInterval
  rw [Finset.sum_image]
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_range] at ha hb
  have ha' : a % p = a := Nat.mod_eq_of_lt (lt_of_lt_of_le ha hM)
  have hb' : b % p = b := Nat.mod_eq_of_lt (lt_of_lt_of_le hb hM)
  have hval := congrArg ZMod.val hab
  simp only [ZMod.val_natCast, ha', hb'] at hval
  exact hval

private lemma norm_one_sub_exp_I_mul (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ = 2 * |Real.sin (θ / 2)| := by
  have h1 : (1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
        (Complex.exp ((-(θ / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have ha : ((θ / 2 : ℝ) : ℂ) * Complex.I + (-(θ / 2 : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast; ring
    have hb : ((θ / 2 : ℝ) : ℂ) * Complex.I + ((θ / 2 : ℝ) : ℂ) * Complex.I =
        (θ : ℂ) * Complex.I := by
      push_cast; ring
    rw [ha, hb, Complex.exp_zero]
  have h2 : Complex.exp ((-(θ / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) =
      ((-2 * Real.sin (θ / 2) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h1, h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  norm_num

private lemma norm_intervalFourier_le {p M : ℕ} [NeZero p] (hM : M ≤ p)
    {k : ZMod p} (hk : k ≠ 0) :
    ‖∑ y ∈ zmodInterval p M, addChar p (-(k * y))‖ ≤
      (p : ℝ) / (2 * (min k.val (p - k.val) : ℝ)) := by
  rw [sum_zmodInterval_eq_range hM]
  let z : ℂ := addChar p (-k)
  have hpow : ∀ m : ℕ, addChar p (-(k * (m : ZMod p))) = z ^ m := by
    intro m
    induction m with
    | zero => simp [addChar_zero]
    | succ m ih =>
      rw [pow_succ, ← ih, ← addChar_add]
      congr 1
      push_cast
      ring
  simp_rw [hpow]
  have hz_ne1 : z ≠ 1 := by
    refine addChar_ne_one_of_ne_zero ?_
    exact neg_ne_zero.mpr hk
  have hgeom : (∑ m ∈ Finset.range M, z ^ m) * (z - 1) = z ^ M - 1 := geom_sum_mul z M
  have hnum : ‖z ^ M - 1‖ ≤ 2 := by
    calc ‖z ^ M - 1‖ ≤ ‖z ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ M + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [norm_addChar, one_pow]; norm_num
  have hden_eq : ‖z - 1‖ = 2 * |Real.sin (Real.pi * (k.val : ℝ) / (p : ℝ))| := by
    have hnorm_inv : ‖z - 1‖ = ‖(1 : ℂ) - addChar p k‖ := by
      have hz : z = (addChar p k)⁻¹ := addChar_neg p k
      have hunit : ‖addChar p k‖ = 1 := norm_addChar p k
      have hmul : addChar p k * (z - 1) = (1 : ℂ) - addChar p k := by
        rw [mul_sub, hz, mul_inv_cancel₀ (by intro h0; rw [h0, norm_zero] at hunit; norm_num at hunit),
          mul_one]
      calc ‖z - 1‖ = 1 * ‖z - 1‖ := (one_mul _).symm
        _ = ‖addChar p k‖ * ‖z - 1‖ := by rw [hunit]
        _ = ‖addChar p k * (z - 1)‖ := (norm_mul _ _).symm
        _ = ‖(1 : ℂ) - addChar p k‖ := by rw [hmul]
    rw [hnorm_inv]
    unfold addChar
    have harg : 2 * Real.pi * Complex.I * (k.val : ℂ) / (p : ℂ) =
        (((2 * Real.pi * (k.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, norm_one_sub_exp_I_mul]
    congr 2
    ring
  have hsin_lb : 2 * ((min k.val (p - k.val) : ℝ) / (p : ℝ)) ≤
      |Real.sin (Real.pi * (k.val : ℝ) / (p : ℝ))| := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
    have hk_lt : k.val < p := ZMod.val_lt k
    by_cases hle : 2 * k.val ≤ p
    · have hmin : min (k.val : ℝ) ((p : ℝ) - (k.val : ℝ)) = (k.val : ℝ) :=
        min_eq_left (by
          have h2k : (k.val : ℝ) + (k.val : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : k.val + k.val ≤ p)
          linarith)
      rw [hmin]
      have hx0 : 0 ≤ Real.pi * (k.val : ℝ) / (p : ℝ) := by positivity
      have hx1 : Real.pi * (k.val : ℝ) / (p : ℝ) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hp_pos (by norm_num)]
        have h2k : (2 : ℝ) * (k.val : ℝ) ≤ (p : ℝ) := by exact_mod_cast hle
        nlinarith [Real.pi_pos]
      have hms := Real.mul_le_sin hx0 hx1
      have hpos : 0 ≤ Real.sin (Real.pi * (k.val : ℝ) / (p : ℝ)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hx0 (hx1.trans (by linarith [Real.pi_pos]))
      rw [abs_of_nonneg hpos]
      calc 2 * ((k.val : ℝ) / (p : ℝ))
          = 2 / Real.pi * (Real.pi * (k.val : ℝ) / (p : ℝ)) := by
            field_simp [Real.pi_ne_zero]
        _ ≤ Real.sin (Real.pi * (k.val : ℝ) / (p : ℝ)) := hms
    · have hmin : min (k.val : ℝ) ((p : ℝ) - (k.val : ℝ)) = ((p - k.val : ℕ) : ℝ) := by
        rw [min_eq_right (by
          have h2k : (p : ℝ) ≤ (k.val : ℝ) + (k.val : ℝ) := by exact_mod_cast (by omega : p ≤ k.val + k.val)
          linarith), Nat.cast_sub hk_lt.le]
      rw [hmin]
      have hsub_eq : Real.sin (Real.pi * (k.val : ℝ) / (p : ℝ)) =
          Real.sin (Real.pi * ((p - k.val : ℕ) : ℝ) / (p : ℝ)) := by
        rw [← Real.sin_pi_sub]
        congr 1
        rw [Nat.cast_sub hk_lt.le]
        field_simp [hp_pos.ne']
      rw [hsub_eq]
      have hx0 : 0 ≤ Real.pi * ((p - k.val : ℕ) : ℝ) / (p : ℝ) := by positivity
      have hx1 : Real.pi * ((p - k.val : ℕ) : ℝ) / (p : ℝ) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hp_pos (by norm_num)]
        have h2pk : (2 : ℝ) * ((p - k.val : ℕ) : ℝ) ≤ (p : ℝ) := by
          have : 2 * (p - k.val) ≤ p := by omega
          exact_mod_cast this
        nlinarith [Real.pi_pos]
      have hms := Real.mul_le_sin hx0 hx1
      have hpos : 0 ≤ Real.sin (Real.pi * ((p - k.val : ℕ) : ℝ) / (p : ℝ)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hx0 (hx1.trans (by linarith [Real.pi_pos]))
      rw [abs_of_nonneg hpos]
      calc 2 * (((p - k.val : ℕ) : ℝ) / (p : ℝ))
          = 2 / Real.pi * (Real.pi * ((p - k.val : ℕ) : ℝ) / (p : ℝ)) := by
            field_simp [Real.pi_ne_zero]
        _ ≤ Real.sin (Real.pi * ((p - k.val : ℕ) : ℝ) / (p : ℝ)) := hms
  have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h0 => hk (by
    rw [← ZMod.natCast_zmod_val k, h0, Nat.cast_zero])
  have hpk_pos : 0 < p - k.val := Nat.sub_pos_of_lt (ZMod.val_lt k)
  have hmin_pos : (0 : ℝ) < (min k.val (p - k.val) : ℝ) :=
    lt_min (Nat.cast_pos.mpr hk_pos) (sub_pos.mpr (Nat.cast_lt.mpr (ZMod.val_lt k)))
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hden_lb : 4 * (min k.val (p - k.val) : ℝ) / (p : ℝ) ≤ ‖z - 1‖ := by
    rw [hden_eq]
    have heq4 : 4 * (min k.val (p - k.val) : ℝ) / (p : ℝ) =
        2 * (2 * ((min k.val (p - k.val) : ℝ) / (p : ℝ))) := by ring
    linarith
  have hden_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne1)
  have hnorm_mul : ‖∑ m ∈ Finset.range M, z ^ m‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    exact hnum
  have hdiv : ‖∑ m ∈ Finset.range M, z ^ m‖ ≤ 2 / ‖z - 1‖ :=
    (le_div_iff₀ hden_pos).mpr hnorm_mul
  calc ‖∑ m ∈ Finset.range M, z ^ m‖ ≤ 2 / ‖z - 1‖ := hdiv
    _ ≤ 2 / (4 * (min k.val (p - k.val) : ℝ) / (p : ℝ)) := by
        gcongr
    _ = (p : ℝ) / (2 * (min k.val (p - k.val) : ℝ)) := by
        field_simp [hp_pos.ne', hmin_pos.ne']
        ring

private lemma harmonic_le_one_add_log (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (max m 1 : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hm1 hm2)
        rw [Real.log_div hm1.ne' hm2.ne'] at hlog
        have heq : 1 - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) =
            1 / ((m + 2 : ℕ) : ℝ) := by
          push_cast
          field_simp [hm2.ne']
          ring
        linarith
      have hmax1 : max ((m + 1 : ℕ) : ℝ) 1 = ((m + 1 : ℕ) : ℝ) :=
        max_eq_left (by exact_mod_cast (by omega : 1 ≤ m + 1))
      have hmax2 : max ((m + 2 : ℕ) : ℝ) 1 = ((m + 2 : ℕ) : ℝ) :=
        max_eq_left (by exact_mod_cast (by omega : 1 ≤ m + 2))
      rw [hmax1] at ih
      rw [hmax2]
      linarith

private lemma sum_norm_intervalFourier_ne_zero {p M : ℕ} [NeZero p] (hp : 3 ≤ p) (hM : M ≤ p) :
    ∑ k ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      ‖∑ y ∈ zmodInterval p M, addChar p (-(k * y))‖ ≤ (p : ℝ) * (1 + Real.log (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have h1 : ∑ k ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        ‖∑ y ∈ zmodInterval p M, addChar p (-(k * y))‖ ≤
      ∑ k ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        (p : ℝ) / (2 * (min k.val (p - k.val) : ℝ)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    exact norm_intervalFourier_le hM (Finset.ne_of_mem_erase hk)
  have h2 : ∑ k ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        (p : ℝ) / (2 * (min k.val (p - k.val) : ℝ)) =
      ∑ j ∈ Finset.Icc 1 (p - 1), (p : ℝ) / (2 * (min j (p - j) : ℝ)) := by
    refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc]
      have hne : k ≠ 0 := Finset.ne_of_mem_erase hk
      have hpos : 0 < k.val := Nat.pos_of_ne_zero fun h0 => hne (by
        rw [← ZMod.natCast_zmod_val k, h0, Nat.cast_zero])
      have hlt : k.val < p := ZMod.val_lt k
      omega
    · intro k₁ _ k₂ _ hval
      rw [← ZMod.natCast_zmod_val k₁, ← ZMod.natCast_zmod_val k₂, hval]
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨(j : ZMod p), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro h0
        have hval := congrArg ZMod.val h0
        simp only [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : j < p)] at hval
        omega
      · simp [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : j < p)]
    · intro k _
      rfl
  have hsplit : ∑ j ∈ Finset.Icc 1 (p - 1), (p : ℝ) / (2 * (min j (p - j) : ℝ)) ≤
      (p : ℝ) * ∑ j ∈ Finset.Icc 1 (p / 2), (1 : ℝ) / (j : ℝ) := by
    have hIcc_union : Finset.Icc 1 (p - 1) =
        Finset.Icc 1 (p / 2) ∪ Finset.Icc (p / 2 + 1) (p - 1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (p / 2)) (Finset.Icc (p / 2 + 1) (p - 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Icc] at hj1 hj2
      omega
    rw [hIcc_union, Finset.sum_union hdisj]
    have hleft : ∑ j ∈ Finset.Icc 1 (p / 2), (p : ℝ) / (2 * (min j (p - j) : ℝ)) =
        ((p : ℝ) / 2) * ∑ j ∈ Finset.Icc 1 (p / 2), (1 : ℝ) / (j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Icc] at hj
      have hmin : min (j : ℝ) ((p : ℝ) - (j : ℝ)) = (j : ℝ) :=
        min_eq_left (by
          have h2j : (j : ℝ) + (j : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : j + j ≤ p)
          linarith)
      rw [hmin]
      ring
    have hright : ∑ j ∈ Finset.Icc (p / 2 + 1) (p - 1), (p : ℝ) / (2 * (min j (p - j) : ℝ)) ≤
        ((p : ℝ) / 2) * ∑ j ∈ Finset.Icc 1 (p / 2), (1 : ℝ) / (j : ℝ) := by
      have hbij : ∑ j ∈ Finset.Icc (p / 2 + 1) (p - 1), (p : ℝ) / (2 * (min j (p - j) : ℝ)) =
          ∑ r ∈ Finset.Icc 1 (p - 1 - p / 2), (p : ℝ) / (2 * (r : ℝ)) := by
        refine Finset.sum_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro r hr
          simp only [Finset.mem_Icc] at hr
          exact ⟨p - r, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          have hmin : min (j : ℝ) ((p : ℝ) - (j : ℝ)) = ((p - j : ℕ) : ℝ) := by
            rw [min_eq_right (by
              have h2j : (p : ℝ) ≤ (j : ℝ) + (j : ℝ) := by exact_mod_cast (by omega : p ≤ j + j)
              linarith), Nat.cast_sub (by omega)]
          rw [hmin]
      rw [hbij]
      have hsub : Finset.Icc 1 (p - 1 - p / 2) ⊆ Finset.Icc 1 (p / 2) := by
        intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
      have hle_sum : ∑ r ∈ Finset.Icc 1 (p - 1 - p / 2), (p : ℝ) / (2 * (r : ℝ)) ≤
          ∑ r ∈ Finset.Icc 1 (p / 2), (p : ℝ) / (2 * (r : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => by positivity
      calc ∑ r ∈ Finset.Icc 1 (p - 1 - p / 2), (p : ℝ) / (2 * (r : ℝ))
          ≤ ∑ r ∈ Finset.Icc 1 (p / 2), (p : ℝ) / (2 * (r : ℝ)) := hle_sum
        _ = ((p : ℝ) / 2) * ∑ r ∈ Finset.Icc 1 (p / 2), (1 : ℝ) / (r : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
    linarith
  have hlog_le : Real.log (max ((p / 2 : ℕ) : ℝ) 1) ≤ Real.log (p : ℝ) := by
    apply Real.log_le_log (by positivity)
    exact max_le (by exact_mod_cast Nat.div_le_self p 2) (by exact_mod_cast (by omega : 1 ≤ p))
  calc ∑ k ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        ‖∑ y ∈ zmodInterval p M, addChar p (-(k * y))‖
      ≤ (p : ℝ) * ∑ j ∈ Finset.Icc 1 (p / 2), (1 : ℝ) / (j : ℝ) :=
        h1.trans (h2 ▸ hsplit)
    _ ≤ (p : ℝ) * (1 + Real.log (max ((p / 2 : ℕ) : ℝ) 1)) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log (p / 2)) hp_pos.le
    _ ≤ (p : ℝ) * (1 + Real.log (p : ℝ)) := by
        gcongr

private lemma sum_norm_intervalFourier_univ {p M : ℕ} [NeZero p] (hp : 3 ≤ p) (hM : M ≤ p) :
    ∑ k : ZMod p, ‖∑ y ∈ zmodInterval p M, addChar p (-(k * y))‖ ≤
      (p : ℝ) * (2 + Real.log (p : ℝ)) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  have h0 : ‖∑ y ∈ zmodInterval p M, addChar p (-((0 : ZMod p) * y))‖ ≤ (p : ℝ) := by
    simp only [zero_mul, neg_zero, addChar_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      Complex.norm_natCast, card_zmodInterval hM]
    exact_mod_cast hM
  have hrest := sum_norm_intervalFourier_ne_zero hp hM
  linarith

/-! ### Section 4: Elementary iterated-square-root log-decay bounds -/

private lemma log_le_eight_eighth_root {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 8 * Real.sqrt (Real.sqrt (Real.sqrt x)) := by
  have hx0 : 0 < x := by linarith
  have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hs2 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs1
  have hs3 : 0 < Real.sqrt (Real.sqrt (Real.sqrt x)) := Real.sqrt_pos.mpr hs2
  have hlog : Real.log (Real.sqrt (Real.sqrt (Real.sqrt x))) = Real.log x / 8 := by
    rw [Real.log_sqrt hs2.le, Real.log_sqrt hs1.le, Real.log_sqrt hx0.le]
    ring
  have hle := Real.log_le_sub_one_of_pos hs3
  linarith

private lemma two_add_log_cube_div_sqrt_le {x : ℝ} (hx : 1 ≤ x) :
    (2 + Real.log x) ^ 3 / Real.sqrt x ≤ 1000 / Real.sqrt (Real.sqrt (Real.sqrt x)) := by
  have hx0 : 0 < x := by linarith
  let u : ℝ := Real.sqrt (Real.sqrt (Real.sqrt x))
  have hu1 : 1 ≤ u := by
    have h1 : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
    have h2 : 1 ≤ Real.sqrt (Real.sqrt x) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h2
  have hu_pos : 0 < u := by linarith
  have hu4 : u ^ 4 = Real.sqrt x := by
    have hu2 : u ^ 2 = Real.sqrt (Real.sqrt x) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (Real.sqrt x)) ^ 2 := by rw [hu2]
      _ = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h2log : 2 + Real.log x ≤ 10 * u := by
    have hl := log_le_eight_eighth_root hx
    linarith
  have h2log_nn : 0 ≤ 2 + Real.log x := by
    have : 0 ≤ Real.log x := Real.log_nonneg hx
    linarith
  have hcube : (2 + Real.log x) ^ 3 ≤ 1000 * u ^ 3 := by
    calc (2 + Real.log x) ^ 3 ≤ (10 * u) ^ 3 := pow_le_pow_left₀ h2log_nn h2log 3
      _ = 1000 * u ^ 3 := by ring
  change (2 + Real.log x) ^ 3 / Real.sqrt x ≤ 1000 / u
  rw [← hu4]
  calc (2 + Real.log x) ^ 3 / u ^ 4 ≤ (1000 * u ^ 3) / u ^ 4 :=
        div_le_div_of_nonneg_right hcube (by positivity)
    _ = 1000 / u := by field_simp [hu_pos.ne']

private lemma one_add_log_div_sqrt_le {x : ℝ} (hx : 1 ≤ x) :
    (1 + Real.log x) / Real.sqrt x ≤ 1000 / Real.sqrt (Real.sqrt (Real.sqrt x)) := by
  have h1 : 1 + Real.log x ≤ 2 + Real.log x := by linarith
  have h2 : 1 ≤ 2 + Real.log x := by linarith [Real.log_nonneg hx]
  have hpow : 1 + Real.log x ≤ (2 + Real.log x) ^ 3 := by
    have hsq : 1 ≤ (2 + Real.log x) ^ 2 := by nlinarith
    nlinarith
  calc (1 + Real.log x) / Real.sqrt x ≤ (2 + Real.log x) ^ 3 / Real.sqrt x := by
        gcongr
    _ ≤ 1000 / Real.sqrt (Real.sqrt (Real.sqrt x)) := two_add_log_cube_div_sqrt_le hx

private lemma tendsto_inv_eighth_root_atTop :
    Tendsto (fun n : ℕ => 1000 / Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil ((1000 / ε + 1) ^ 8), fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hbase : 1000 / ε + 1 ≤ Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) := by
    have hpos : 0 ≤ 1000 / ε + 1 := by positivity
    have h8 : (1000 / ε + 1) ^ 8 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have h4 : (1000 / ε + 1) ^ 4 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (1000 / ε + 1) ^ 4)]
      apply Real.sqrt_le_sqrt
      linarith [show ((1000 / ε + 1) ^ 4) ^ 2 = (1000 / ε + 1) ^ 8 by ring]
    have h2 : (1000 / ε + 1) ^ 2 ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (1000 / ε + 1) ^ 2)]
      apply Real.sqrt_le_sqrt
      linarith [show ((1000 / ε + 1) ^ 2) ^ 2 = (1000 / ε + 1) ^ 4 by ring]
    rw [← Real.sqrt_sq hpos]
    exact Real.sqrt_le_sqrt h2
  have hu_pos : 0 < Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) := by
    have : 0 < 1000 / ε + 1 := by positivity
    linarith
  rw [abs_of_nonneg (by positivity)]
  rw [div_lt_iff₀ hu_pos]
  have h1 : 1000 / ε < Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) := by linarith
  have h2 := (div_lt_iff₀ hε).mp h1
  linarith

/-! ### Section 5: Quadratic Bohr sets: density and Fourier pseudorandomness -/

private def quadBohr (p M : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter fun n : ZMod p => n ^ 2 ∈ zmodInterval p M

private lemma fourierCoeff_quadBohr_bound {p M : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hM : M ≤ p)
    {ξ : ZMod p} (hξ : ξ ≠ 0) :
    ‖fourierCoeff p (quadBohr p M) ξ‖ ≤ (1 + Real.log (p : ℝ)) / Real.sqrt (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_ne0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ n ∈ quadBohr p M, addChar p (-(ξ * n)) =
      (1 / (p : ℂ)) * ∑ k ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        (∑ y ∈ zmodInterval p M, addChar p (-(k * y))) *
        (∑ n : ZMod p, addChar p (k * n ^ 2 - ξ * n)) := by
    have hfilt : ∑ n ∈ quadBohr p M, addChar p (-(ξ * n)) =
        ∑ n : ZMod p, (if n ^ 2 ∈ zmodInterval p M then (1 : ℂ) else 0) *
          addChar p (-(ξ * n)) := by
      simp [quadBohr, Finset.sum_filter]
    rw [hfilt]
    simp_rw [indicator_eq_fourier (zmodInterval p M)]
    have h1 : ∀ n : ZMod p,
        (1 / (p : ℂ) * ∑ k : ZMod p, (∑ y ∈ zmodInterval p M, addChar p (-(k * y))) * addChar p (k * n ^ 2)) *
          addChar p (-(ξ * n)) =
        1 / (p : ℂ) * ∑ k : ZMod p, (∑ y ∈ zmodInterval p M, addChar p (-(k * y))) *
          (addChar p (k * n ^ 2) * addChar p (-(ξ * n))) := fun n => by
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [h1, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    have h0 : ∑ n : ZMod p, (∑ y ∈ zmodInterval p M, addChar p (-((0 : ZMod p) * y))) *
        (addChar p (0 * n ^ 2) * addChar p (-(ξ * n))) = 0 := by
      simp_rw [zero_mul, addChar_zero, one_mul, ← Finset.mul_sum]
      have hneg : ∑ n : ZMod p, addChar p (-(ξ * n)) = ∑ n : ZMod p, addChar p ((-ξ) * n) := by
        refine Finset.sum_congr rfl fun n _ => by congr 1; ring
      rw [hneg, sum_addChar_mul, if_neg (neg_ne_zero.mpr hξ), mul_zero]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← addChar_add]
    congr 1
    ring
  unfold fourierCoeff
  rw [hsum, ← mul_assoc, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have htri : ‖∑ k ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        (∑ y ∈ zmodInterval p M, addChar p (-(k * y))) *
        (∑ n : ZMod p, addChar p (k * n ^ 2 - ξ * n))‖ ≤
      ((p : ℝ) * (1 + Real.log (p : ℝ))) * Real.sqrt (p : ℝ) := by
    calc ‖∑ k ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          (∑ y ∈ zmodInterval p M, addChar p (-(k * y))) *
          (∑ n : ZMod p, addChar p (k * n ^ 2 - ξ * n))‖
        ≤ ∑ k ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            ‖(∑ y ∈ zmodInterval p M, addChar p (-(k * y))) *
              (∑ n : ZMod p, addChar p (k * n ^ 2 - ξ * n))‖ := norm_sum_le _ _
      _ = ∑ k ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            ‖∑ y ∈ zmodInterval p M, addChar p (-(k * y))‖ * Real.sqrt (p : ℝ) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [norm_mul, norm_gauss1 hp (Finset.ne_of_mem_erase hk) ξ]
      _ = (∑ k ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            ‖∑ y ∈ zmodInterval p M, addChar p (-(k * y))‖) * Real.sqrt (p : ℝ) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((p : ℝ) * (1 + Real.log (p : ℝ))) * Real.sqrt (p : ℝ) :=
          mul_le_mul_of_nonneg_right (sum_norm_intervalFourier_ne_zero hp hM) (Real.sqrt_nonneg _)
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  calc 1 / (p : ℝ) * (1 / (p : ℝ)) *
        ‖∑ k ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          (∑ y ∈ zmodInterval p M, addChar p (-(k * y))) *
          (∑ n : ZMod p, addChar p (k * n ^ 2 - ξ * n))‖
      ≤ 1 / (p : ℝ) * (1 / (p : ℝ)) * (((p : ℝ) * (1 + Real.log (p : ℝ))) * Real.sqrt (p : ℝ)) := by
        gcongr
    _ = (1 + Real.log (p : ℝ)) / Real.sqrt (p : ℝ) := by
        have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
        field_simp [hp_pos.ne', hsqrt_pos.ne']
        nlinarith [hsq]

private lemma card_quadBohr_diff_le {p M : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hM : M ≤ p) :
    |((quadBohr p M).card : ℝ) - (M : ℝ)| ≤ Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_ne0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : ((quadBohr p M).card : ℂ) - (M : ℂ) =
      (1 / (p : ℂ)) * ∑ k ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        (∑ y ∈ zmodInterval p M, addChar p (-(k * y))) *
        (∑ n : ZMod p, addChar p (k * n ^ 2 - 0 * n)) := by
    have hcard : ((quadBohr p M).card : ℂ) =
        ∑ n : ZMod p, (if n ^ 2 ∈ zmodInterval p M then (1 : ℂ) else 0) := by
      simp [quadBohr, Finset.sum_filter]
    rw [hcard]
    simp_rw [indicator_eq_fourier (zmodInterval p M), ← Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    have h0 : (1 / (p : ℂ)) * ∑ n : ZMod p,
        (∑ y ∈ zmodInterval p M, addChar p (-((0 : ZMod p) * y))) * addChar p (0 * n ^ 2) =
        (M : ℂ) := by
      simp [addChar_zero, card_zmodInterval hM, ZMod.card]
      field_simp [hp_ne0]
    rw [mul_add, h0, add_sub_cancel_left]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => by simp
  have hnorm : |((quadBohr p M).card : ℝ) - (M : ℝ)| =
      ‖((quadBohr p M).card : ℂ) - (M : ℂ)‖ := by
    have hcast : Complex.ofReal (((quadBohr p M).card : ℝ) - (M : ℝ)) =
        ((quadBohr p M).card : ℂ) - (M : ℂ) := by push_cast; rfl
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, hdiff, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have htri : ‖∑ k ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        (∑ y ∈ zmodInterval p M, addChar p (-(k * y))) *
        (∑ n : ZMod p, addChar p (k * n ^ 2 - 0 * n))‖ ≤
      ((p : ℝ) * (1 + Real.log (p : ℝ))) * Real.sqrt (p : ℝ) := by
    calc ‖∑ k ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          (∑ y ∈ zmodInterval p M, addChar p (-(k * y))) *
          (∑ n : ZMod p, addChar p (k * n ^ 2 - 0 * n))‖
        ≤ ∑ k ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            ‖(∑ y ∈ zmodInterval p M, addChar p (-(k * y))) *
              (∑ n : ZMod p, addChar p (k * n ^ 2 - 0 * n))‖ := norm_sum_le _ _
      _ = (∑ k ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            ‖∑ y ∈ zmodInterval p M, addChar p (-(k * y))‖) * Real.sqrt (p : ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [norm_mul, norm_gauss1 hp (Finset.ne_of_mem_erase hk) 0]
      _ ≤ ((p : ℝ) * (1 + Real.log (p : ℝ))) * Real.sqrt (p : ℝ) :=
          mul_le_mul_of_nonneg_right (sum_norm_intervalFourier_ne_zero hp hM) (Real.sqrt_nonneg _)
  calc 1 / (p : ℝ) * ‖∑ k ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        (∑ y ∈ zmodInterval p M, addChar p (-(k * y))) *
        (∑ n : ZMod p, addChar p (k * n ^ 2 - 0 * n))‖
      ≤ 1 / (p : ℝ) * (((p : ℝ) * (1 + Real.log (p : ℝ))) * Real.sqrt (p : ℝ)) := by gcongr
    _ = Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) := by
        field_simp [hp_pos.ne']

/-! ### Section 6: Lower bound on 4-term arithmetic progressions in `quadBohr p M` -/

private def countTriple (p L : ℕ) [NeZero p] : ℕ :=
  ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun x =>
    x.1 ^ 2 ∈ zmodInterval p L ∧
    2 * x.1 * x.2 ∈ zmodInterval p L ∧
    x.2 ^ 2 ∈ zmodInterval p L).card

private lemma countTriple_le_count4AP {p M : ℕ} [NeZero p] :
    countTriple p (M / 14) ≤ count4AP p (quadBohr p M) := by
  unfold countTriple count4AP
  refine Finset.card_le_card fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, quadBohr, zmodInterval,
    Finset.mem_image, Finset.mem_range] at hx ⊢
  obtain ⟨⟨u, hu, hux⟩, ⟨v, hv, hvx⟩, ⟨w, hw, hwx⟩⟩ := hx
  refine ⟨⟨u, by omega, hux⟩, ?_, ?_, ?_⟩
  · refine ⟨u + v + w, by omega, ?_⟩
    push_cast
    rw [hux, hvx, hwx]
    ring
  · refine ⟨u + 2 * v + 4 * w, by omega, ?_⟩
    push_cast
    rw [hux, hvx, hwx]
    ring
  · refine ⟨u + 3 * v + 9 * w, by omega, ?_⟩
    push_cast
    rw [hux, hvx, hwx]
    ring

private lemma countTriple_lower_bound {p L : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hL : L ≤ p) :
    (L : ℝ) ^ 3 / (p : ℝ) -
      ((p : ℝ) * (2 + Real.log (p : ℝ)) ^ 3 +
       (p : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) +
       (p : ℝ) * Real.sqrt (p : ℝ) * (2 + Real.log (p : ℝ)) ^ 2) ≤
      (countTriple p L : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_ne0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let J : Finset (ZMod p) := zmodInterval p L
  let F : ZMod p → ℂ := fun k => ∑ y ∈ J, addChar p (-(k * y))
  let S : ZMod p → ZMod p → ZMod p → ℂ := fun k₁ k₂ k₃ =>
    ∑ n : ZMod p, ∑ r : ZMod p, addChar p (k₁ * n ^ 2 + 2 * k₂ * n * r + k₃ * r ^ 2)
  have hident : (countTriple p L : ℂ) =
      (1 / (p : ℂ) ^ 3) * ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ k₃ : ZMod p,
        F k₁ * F k₂ * F k₃ * S k₁ k₂ k₃ := by
    have hc : (countTriple p L : ℂ) =
        ∑ n : ZMod p, ∑ r : ZMod p,
          (if n ^ 2 ∈ J then (1 : ℂ) else 0) *
          (if 2 * n * r ∈ J then (1 : ℂ) else 0) *
          (if r ^ 2 ∈ J then (1 : ℂ) else 0) := by
      rw [countTriple]
      have hcard : (((Finset.univ : Finset (ZMod p × ZMod p)).filter fun x =>
          x.1 ^ 2 ∈ J ∧ 2 * x.1 * x.2 ∈ J ∧ x.2 ^ 2 ∈ J).card : ℂ) =
          ∑ x : ZMod p × ZMod p,
            (if x.1 ^ 2 ∈ J then (1 : ℂ) else 0) *
            (if 2 * x.1 * x.2 ∈ J then (1 : ℂ) else 0) *
            (if x.2 ^ 2 ∈ J then (1 : ℂ) else 0) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h1 : x.1 ^ 2 ∈ J <;> by_cases h2 : 2 * x.1 * x.2 ∈ J <;> by_cases h3 : x.2 ^ 2 ∈ J <;>
          simp [h1, h2, h3]
      rw [hcard, Fintype.sum_prod_type]
    rw [hc]
    have hterm : ∀ n r : ZMod p,
        (if n ^ 2 ∈ J then (1 : ℂ) else 0) *
        (if 2 * n * r ∈ J then (1 : ℂ) else 0) *
        (if r ^ 2 ∈ J then (1 : ℂ) else 0) =
        (1 / (p : ℂ) ^ 3) * ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ k₃ : ZMod p,
          F k₁ * F k₂ * F k₃ * addChar p (k₁ * n ^ 2 + 2 * k₂ * n * r + k₃ * r ^ 2) := by
      intro n r
      rw [indicator_eq_fourier J (n ^ 2), indicator_eq_fourier J (2 * n * r),
        indicator_eq_fourier J (r ^ 2)]
      calc (1 / (p : ℂ) * ∑ k₁ : ZMod p, F k₁ * addChar p (k₁ * n ^ 2)) *
            (1 / (p : ℂ) * ∑ k₂ : ZMod p, F k₂ * addChar p (k₂ * (2 * n * r))) *
            (1 / (p : ℂ) * ∑ k₃ : ZMod p, F k₃ * addChar p (k₃ * r ^ 2))
          = (1 / (p : ℂ) ^ 3) *
            ((∑ k₁ : ZMod p, F k₁ * addChar p (k₁ * n ^ 2)) *
             (∑ k₂ : ZMod p, F k₂ * addChar p (k₂ * (2 * n * r))) *
             (∑ k₃ : ZMod p, F k₃ * addChar p (k₃ * r ^ 2))) := by ring
        _ = (1 / (p : ℂ) ^ 3) * ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ k₃ : ZMod p,
              F k₁ * F k₂ * F k₃ * addChar p (k₁ * n ^ 2 + 2 * k₂ * n * r + k₃ * r ^ 2) := by
            congr 1
            rw [Finset.sum_mul (s := Finset.univ) (f := fun k₁ => F k₁ * addChar p (k₁ * n ^ 2))]
            rw [Finset.sum_mul (s := Finset.univ)]
            refine Finset.sum_congr rfl fun k₁ _ => ?_
            rw [Finset.mul_sum (s := Finset.univ) (f := fun k₂ => F k₂ * addChar p (k₂ * (2 * n * r)))]
            rw [Finset.sum_mul (s := Finset.univ)]
            refine Finset.sum_congr rfl fun k₂ _ => ?_
            rw [Finset.mul_sum (s := Finset.univ) (f := fun k₃ => F k₃ * addChar p (k₃ * r ^ 2))]
            refine Finset.sum_congr rfl fun k₃ _ => ?_
            rw [addChar_add, addChar_add]
            have h2k : k₂ * (2 * n * r) = 2 * k₂ * n * r := by ring
            rw [h2k]
            ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    calc ∑ n : ZMod p, ∑ r : ZMod p, ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ k₃ : ZMod p,
          F k₁ * F k₂ * F k₃ * addChar p (k₁ * n ^ 2 + 2 * k₂ * n * r + k₃ * r ^ 2)
        = ∑ n : ZMod p, ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ k₃ : ZMod p, ∑ r : ZMod p,
            F k₁ * F k₂ * F k₃ * addChar p (k₁ * n ^ 2 + 2 * k₂ * n * r + k₃ * r ^ 2) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₂ _ => Finset.sum_comm
      _ = ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ k₃ : ZMod p, ∑ n : ZMod p, ∑ r : ZMod p,
            F k₁ * F k₂ * F k₃ * addChar p (k₁ * n ^ 2 + 2 * k₂ * n * r + k₃ * r ^ 2) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₂ _ => Finset.sum_comm
      _ = ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ k₃ : ZMod p, F k₁ * F k₂ * F k₃ * S k₁ k₂ k₃ := by
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ =>
            Finset.sum_congr rfl fun k₃ _ => ?_
          simp_rw [← Finset.mul_sum, S]
  let allK : Finset (ZMod p × ZMod p × ZMod p) := Finset.univ
  have hmain : (1 / (p : ℂ) ^ 3) * (F 0 * F 0 * F 0 * S 0 0 0) = (L : ℂ) ^ 3 / (p : ℂ) := by
    have hF0 : F 0 = (L : ℂ) := by
      simp [F, J, addChar_zero, card_zmodInterval hL]
    have hS0 : S 0 0 0 = (p : ℂ) ^ 2 := by
      simp [S, addChar_zero, ZMod.card, sq]
    rw [hF0, hS0]
    field_simp [hp_ne0]
  have hdiff : (countTriple p L : ℂ) - (L : ℂ) ^ 3 / (p : ℂ) =
      (1 / (p : ℂ) ^ 3) * ∑ t ∈ allK.erase (0, 0, 0),
        F t.1 * F t.2.1 * F t.2.2 * S t.1 t.2.1 t.2.2 := by
    rw [hident, ← hmain]
    have hprod : ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ k₃ : ZMod p,
          F k₁ * F k₂ * F k₃ * S k₁ k₂ k₃ =
        ∑ t ∈ allK, F t.1 * F t.2.1 * F t.2.2 * S t.1 t.2.1 t.2.2 := by
      simp only [allK, Fintype.sum_prod_type]
    rw [hprod, ← Finset.add_sum_erase _ _ (Finset.mem_univ ((0, 0, 0) : ZMod p × ZMod p × ZMod p)),
      mul_add, add_sub_cancel_left]
  have hF_le_p : ∀ k : ZMod p, ‖F k‖ ≤ (p : ℝ) := by
    intro k
    calc ‖F k‖ ≤ ∑ y ∈ J, ‖addChar p (-(k * y))‖ := norm_sum_le _ _
      _ = (L : ℝ) := by simp [J, norm_addChar, card_zmodInterval hL]
      _ ≤ (p : ℝ) := by exact_mod_cast hL
  have hF_univ : ∑ k : ZMod p, ‖F k‖ ≤ (p : ℝ) * (2 + Real.log (p : ℝ)) :=
    sum_norm_intervalFourier_univ hp hL
  have hF_ne0 : ∑ k ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖F k‖ ≤
      (p : ℝ) * (1 + Real.log (p : ℝ)) :=
    sum_norm_intervalFourier_ne_zero hp hL
  let K_nondeg := (allK.erase (0, 0, 0)).filter fun t => t.1 * t.2.2 - t.2.1 ^ 2 ≠ 0
  let K_deg0 := (allK.erase (0, 0, 0)).filter fun t =>
    t.1 * t.2.2 - t.2.1 ^ 2 = 0 ∧ t.1 = 0
  let K_deg1 := (allK.erase (0, 0, 0)).filter fun t =>
    t.1 * t.2.2 - t.2.1 ^ 2 = 0 ∧ t.1 ≠ 0
  have hpart : ∑ t ∈ allK.erase (0, 0, 0), ‖F t.1 * F t.2.1 * F t.2.2 * S t.1 t.2.1 t.2.2‖ =
      (∑ t ∈ K_nondeg, ‖F t.1 * F t.2.1 * F t.2.2 * S t.1 t.2.1 t.2.2‖) +
      (∑ t ∈ K_deg0, ‖F t.1 * F t.2.1 * F t.2.2 * S t.1 t.2.1 t.2.2‖) +
      (∑ t ∈ K_deg1, ‖F t.1 * F t.2.1 * F t.2.2 * S t.1 t.2.1 t.2.2‖) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (allK.erase (0, 0, 0))
      (fun t => t.1 * t.2.2 - t.2.1 ^ 2 ≠ 0)
      (fun t => ‖F t.1 * F t.2.1 * F t.2.2 * S t.1 t.2.1 t.2.2‖)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not
      ((allK.erase (0, 0, 0)).filter fun t => ¬(t.1 * t.2.2 - t.2.1 ^ 2 ≠ 0))
      (fun t => t.1 = 0)
      (fun t => ‖F t.1 * F t.2.1 * F t.2.2 * S t.1 t.2.1 t.2.2‖)).symm
    have hK0 : ((allK.erase (0, 0, 0)).filter fun t => ¬(t.1 * t.2.2 - t.2.1 ^ 2 ≠ 0)).filter
        (fun t => t.1 = 0) = K_deg0 := by
      ext t; simp [K_deg0, and_assoc]
    have hK1 : ((allK.erase (0, 0, 0)).filter fun t => ¬(t.1 * t.2.2 - t.2.1 ^ 2 ≠ 0)).filter
        (fun t => ¬(t.1 = 0)) = K_deg1 := by
      ext t; simp [K_deg1, and_assoc]
    rw [h1, h2, hK0, hK1, add_assoc]
  have hB_nondeg : ∑ t ∈ K_nondeg, ‖F t.1 * F t.2.1 * F t.2.2 * S t.1 t.2.1 t.2.2‖ ≤
      (p : ℝ) ^ 4 * (2 + Real.log (p : ℝ)) ^ 3 := by
    calc ∑ t ∈ K_nondeg, ‖F t.1 * F t.2.1 * F t.2.2 * S t.1 t.2.1 t.2.2‖
        = ∑ t ∈ K_nondeg, ‖F t.1‖ * ‖F t.2.1‖ * ‖F t.2.2‖ * (p : ℝ) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have hdet : t.1 * t.2.2 - t.2.1 ^ 2 ≠ 0 := (Finset.mem_filter.mp ht).2
          rw [norm_mul, norm_mul, norm_mul, norm_gauss2_nondeg hp hdet]
      _ ≤ ∑ t ∈ allK, ‖F t.1‖ * ‖F t.2.1‖ * ‖F t.2.2‖ * (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
      _ = (∑ k₁ : ZMod p, ‖F k₁‖) * (∑ k₂ : ZMod p, ‖F k₂‖) * (∑ k₃ : ZMod p, ‖F k₃‖) * (p : ℝ) := by
          simp only [allK, Fintype.sum_prod_type]
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
          simp_rw [← Finset.sum_mul]
      _ ≤ ((p : ℝ) * (2 + Real.log (p : ℝ))) * ((p : ℝ) * (2 + Real.log (p : ℝ))) *
            ((p : ℝ) * (2 + Real.log (p : ℝ))) * (p : ℝ) := by gcongr
      _ = (p : ℝ) ^ 4 * (2 + Real.log (p : ℝ)) ^ 3 := by ring
  have hB_deg0 : ∑ t ∈ K_deg0, ‖F t.1 * F t.2.1 * F t.2.2 * S t.1 t.2.1 t.2.2‖ ≤
      (p : ℝ) ^ 4 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) := by
    have hbij : ∑ t ∈ K_deg0, ‖F t.1 * F t.2.1 * F t.2.2 * S t.1 t.2.1 t.2.2‖ =
        ∑ k₃ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          ‖F 0‖ * ‖F 0‖ * ‖F k₃‖ * ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      refine Finset.sum_bij (fun t _ => t.2.2) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [K_deg0, Finset.mem_filter, Finset.mem_erase] at ht
        obtain ⟨⟨hne, _⟩, hdet, ht1⟩ := ht
        have ht2 : t.2.1 = 0 := by
          have : t.2.1 ^ 2 = 0 := by simpa [ht1] using hdet
          exact sq_eq_zero_iff.mp this
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro ht3
        exact hne (Prod.ext ht1 (Prod.ext ht2 ht3))
      · intro t₁ ht₁ t₂ ht₂ h3
        simp only [K_deg0, Finset.mem_filter] at ht₁ ht₂
        have h11 : t₁.1 = 0 := ht₁.2.2
        have h21 : t₂.1 = 0 := ht₂.2.2
        have h12 : t₁.2.1 = 0 := sq_eq_zero_iff.mp (by simpa [h11] using ht₁.2.1)
        have h22 : t₂.2.1 = 0 := sq_eq_zero_iff.mp (by simpa [h21] using ht₂.2.1)
        exact Prod.ext (h11.trans h21.symm) (Prod.ext (h12.trans h22.symm) h3)
      · intro k₃ hk₃
        have hne : k₃ ≠ 0 := Finset.ne_of_mem_erase hk₃
        refine ⟨(0, 0, k₃), ?_, rfl⟩
        simp [K_deg0, allK, hne]
      · intro t ht
        simp only [K_deg0, Finset.mem_filter, Finset.mem_erase] at ht
        obtain ⟨⟨hne, _⟩, hdet, ht1⟩ := ht
        have ht2 : t.2.1 = 0 := sq_eq_zero_iff.mp (by simpa [ht1] using hdet)
        have ht3 : t.2.2 ≠ 0 := fun h3 => hne (Prod.ext ht1 (Prod.ext ht2 h3))
        rw [norm_mul, norm_mul, norm_mul, norm_gauss2_deg hp hdet (Or.inr (Or.inr ht3)), ht1, ht2]
    rw [hbij]
    calc ∑ k₃ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          ‖F 0‖ * ‖F 0‖ * ‖F k₃‖ * ((p : ℝ) * Real.sqrt (p : ℝ))
        ≤ ∑ k₃ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          (p : ℝ) * (p : ℝ) * ‖F k₃‖ * ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          refine Finset.sum_le_sum fun k₃ _ => ?_
          gcongr
          · exact hF_le_p 0
          · exact hF_le_p 0
      _ = ((p : ℝ) * (p : ℝ) * ((p : ℝ) * Real.sqrt (p : ℝ))) *
          ∑ k₃ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖F k₃‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₃ _ => by ring
      _ ≤ ((p : ℝ) * (p : ℝ) * ((p : ℝ) * Real.sqrt (p : ℝ))) *
          ((p : ℝ) * (1 + Real.log (p : ℝ))) := by gcongr
      _ = (p : ℝ) ^ 4 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) := by ring
  have hB_deg1 : ∑ t ∈ K_deg1, ‖F t.1 * F t.2.1 * F t.2.2 * S t.1 t.2.1 t.2.2‖ ≤
      (p : ℝ) ^ 4 * Real.sqrt (p : ℝ) * (2 + Real.log (p : ℝ)) ^ 2 := by
    have hbij : ∑ t ∈ K_deg1, ‖F t.1 * F t.2.1 * F t.2.2 * S t.1 t.2.1 t.2.2‖ =
        ∑ q ∈ ((Finset.univ : Finset (ZMod p)).erase 0) ×ˢ (Finset.univ : Finset (ZMod p)),
          ‖F q.1‖ * ‖F q.2‖ * ‖F (q.2 ^ 2 * q.1⁻¹)‖ * ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      refine Finset.sum_bij (fun t _ => (t.1, t.2.1)) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [K_deg1, Finset.mem_filter] at ht
        exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨ht.2.2, Finset.mem_univ _⟩,
          Finset.mem_univ _⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [K_deg1, Finset.mem_filter] at ht₁ ht₂
        have h1 : t₁.1 = t₂.1 := (Prod.mk.inj heq).1
        have h2 : t₁.2.1 = t₂.2.1 := (Prod.mk.inj heq).2
        have h3_1 : t₁.2.2 = t₁.2.1 ^ 2 * t₁.1⁻¹ := by
          have := sub_eq_zero.mp ht₁.2.1
          calc t₁.2.2 = t₁.1⁻¹ * (t₁.1 * t₁.2.2) := by
                rw [← mul_assoc, inv_mul_cancel₀ ht₁.2.2, one_mul]
            _ = t₁.2.1 ^ 2 * t₁.1⁻¹ := by rw [this, mul_comm]
        have h3_2 : t₂.2.2 = t₂.2.1 ^ 2 * t₂.1⁻¹ := by
          have := sub_eq_zero.mp ht₂.2.1
          calc t₂.2.2 = t₂.1⁻¹ * (t₂.1 * t₂.2.2) := by
                rw [← mul_assoc, inv_mul_cancel₀ ht₂.2.2, one_mul]
            _ = t₂.2.1 ^ 2 * t₂.1⁻¹ := by rw [this, mul_comm]
        exact Prod.ext h1 (Prod.ext h2 (by rw [h3_1, h3_2, h1, h2]))
      · intro q hq
        have hq1 : q.1 ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_product.mp hq).1
        refine ⟨(q.1, q.2, q.2 ^ 2 * q.1⁻¹), ?_, rfl⟩
        simp only [K_deg1, Finset.mem_filter, Finset.mem_erase, allK, Finset.mem_univ, and_true]
        refine ⟨fun h => hq1 (congrArg Prod.fst h), ?_, hq1⟩
        rw [mul_comm (q.2 ^ 2) q.1⁻¹, ← mul_assoc, mul_inv_cancel₀ hq1, one_mul, sub_self]
      · intro t ht
        simp only [K_deg1, Finset.mem_filter] at ht
        have h3 : t.2.2 = t.2.1 ^ 2 * t.1⁻¹ := by
          have := sub_eq_zero.mp ht.2.1
          calc t.2.2 = t.1⁻¹ * (t.1 * t.2.2) := by
                rw [← mul_assoc, inv_mul_cancel₀ ht.2.2, one_mul]
            _ = t.2.1 ^ 2 * t.1⁻¹ := by rw [this, mul_comm]
        rw [norm_mul, norm_mul, norm_mul, norm_gauss2_deg hp ht.2.1 (Or.inl ht.2.2), h3]
    rw [hbij]
    calc ∑ q ∈ ((Finset.univ : Finset (ZMod p)).erase 0) ×ˢ (Finset.univ : Finset (ZMod p)),
          ‖F q.1‖ * ‖F q.2‖ * ‖F (q.2 ^ 2 * q.1⁻¹)‖ * ((p : ℝ) * Real.sqrt (p : ℝ))
        ≤ ∑ q ∈ ((Finset.univ : Finset (ZMod p)).erase 0) ×ˢ (Finset.univ : Finset (ZMod p)),
          ‖F q.1‖ * ‖F q.2‖ * (p : ℝ) * ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          refine Finset.sum_le_sum fun q _ => ?_
          gcongr
          exact hF_le_p _
      _ ≤ ∑ q ∈ (Finset.univ : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p)),
          ‖F q.1‖ * ‖F q.2‖ * (p : ℝ) * ((p : ℝ) * Real.sqrt (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
      _ = (∑ k₁ : ZMod p, ‖F k₁‖) * (∑ k₂ : ZMod p, ‖F k₂‖) *
          ((p : ℝ) * ((p : ℝ) * Real.sqrt (p : ℝ))) := by
          rw [Finset.sum_product]
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ ((p : ℝ) * (2 + Real.log (p : ℝ))) * ((p : ℝ) * (2 + Real.log (p : ℝ))) *
          ((p : ℝ) * ((p : ℝ) * Real.sqrt (p : ℝ))) := by gcongr
      _ = (p : ℝ) ^ 4 * Real.sqrt (p : ℝ) * (2 + Real.log (p : ℝ)) ^ 2 := by ring
  have herr : |(countTriple p L : ℝ) - (L : ℝ) ^ 3 / (p : ℝ)| ≤
      (p : ℝ) * (2 + Real.log (p : ℝ)) ^ 3 +
      (p : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) +
      (p : ℝ) * Real.sqrt (p : ℝ) * (2 + Real.log (p : ℝ)) ^ 2 := by
    have hnorm : |(countTriple p L : ℝ) - (L : ℝ) ^ 3 / (p : ℝ)| =
        ‖(countTriple p L : ℂ) - (L : ℂ) ^ 3 / (p : ℂ)‖ := by
      have hcast : Complex.ofReal ((countTriple p L : ℝ) - (L : ℝ) ^ 3 / (p : ℝ)) =
          (countTriple p L : ℂ) - (L : ℂ) ^ 3 / (p : ℂ) := by push_cast; rfl
      rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, hdiff, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
    have hsum_le : ‖∑ t ∈ allK.erase (0, 0, 0), F t.1 * F t.2.1 * F t.2.2 * S t.1 t.2.1 t.2.2‖ ≤
        (p : ℝ) ^ 4 * (2 + Real.log (p : ℝ)) ^ 3 +
        (p : ℝ) ^ 4 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) +
        (p : ℝ) ^ 4 * Real.sqrt (p : ℝ) * (2 + Real.log (p : ℝ)) ^ 2 := by
      calc ‖∑ t ∈ allK.erase (0, 0, 0), F t.1 * F t.2.1 * F t.2.2 * S t.1 t.2.1 t.2.2‖
          ≤ ∑ t ∈ allK.erase (0, 0, 0), ‖F t.1 * F t.2.1 * F t.2.2 * S t.1 t.2.1 t.2.2‖ :=
            norm_sum_le _ _
        _ = (∑ t ∈ K_nondeg, ‖F t.1 * F t.2.1 * F t.2.2 * S t.1 t.2.1 t.2.2‖) +
            (∑ t ∈ K_deg0, ‖F t.1 * F t.2.1 * F t.2.2 * S t.1 t.2.1 t.2.2‖) +
            (∑ t ∈ K_deg1, ‖F t.1 * F t.2.1 * F t.2.2 * S t.1 t.2.1 t.2.2‖) := hpart
        _ ≤ _ := add_le_add (add_le_add hB_nondeg hB_deg0) hB_deg1
    calc 1 / (p : ℝ) ^ 3 *
          ‖∑ t ∈ allK.erase (0, 0, 0), F t.1 * F t.2.1 * F t.2.2 * S t.1 t.2.1 t.2.2‖
        ≤ 1 / (p : ℝ) ^ 3 *
          ((p : ℝ) ^ 4 * (2 + Real.log (p : ℝ)) ^ 3 +
           (p : ℝ) ^ 4 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) +
           (p : ℝ) ^ 4 * Real.sqrt (p : ℝ) * (2 + Real.log (p : ℝ)) ^ 2) := by gcongr
      _ = (p : ℝ) * (2 + Real.log (p : ℝ)) ^ 3 +
          (p : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) +
          (p : ℝ) * Real.sqrt (p : ℝ) * (2 + Real.log (p : ℝ)) ^ 2 := by
          field_simp [hp_pos.ne']
  linarith [(abs_le.mp herr).1]

/-! ### Section 7: Prime sequence and main theorem -/

private noncomputable def nextPrime (n : ℕ) : ℕ :=
  Classical.choose (Nat.exists_infinite_primes n)

private lemma nextPrime_ge (n : ℕ) : n ≤ nextPrime n :=
  (Classical.choose_spec (Nat.exists_infinite_primes n)).1

private lemma nextPrime_prime (n : ℕ) : (nextPrime n).Prime :=
  (Classical.choose_spec (Nat.exists_infinite_primes n)).2

private noncomputable def oddPrimeSeq : ℕ → ℕ
  | 0 => nextPrime 5
  | m + 1 => nextPrime (oddPrimeSeq m + 1)

private lemma oddPrimeSeq_prime (m : ℕ) : (oddPrimeSeq m).Prime := by
  cases m with
  | zero => exact nextPrime_prime 5
  | succ m => exact nextPrime_prime (oddPrimeSeq m + 1)

private lemma oddPrimeSeq_strictMono : StrictMono oddPrimeSeq :=
  strictMono_nat_of_lt_succ fun m =>
    lt_of_lt_of_le (Nat.lt_succ_self (oddPrimeSeq m)) (nextPrime_ge (oddPrimeSeq m + 1))

private lemma oddPrimeSeq_ge_five (m : ℕ) : 5 ≤ oddPrimeSeq m := by
  have h0 : 5 ≤ oddPrimeSeq 0 := nextPrime_ge 5
  exact h0.trans (oddPrimeSeq_strictMono.monotone (Nat.zero_le m))

private lemma oddPrimeSeq_ge_three (m : ℕ) : 3 ≤ oddPrimeSeq m :=
  le_trans (by norm_num) (oddPrimeSeq_ge_five m)

private lemma oddPrimeSeq_neZero (m : ℕ) : NeZero (oddPrimeSeq m) :=
  ⟨(oddPrimeSeq_prime m).ne_zero⟩

private lemma tendsto_oddPrimeSeq_atTop : Tendsto oddPrimeSeq atTop atTop :=
  oddPrimeSeq_strictMono.tendsto_atTop

end OMA.P_mo_414931

/-! ### Main Theorem -/

open OMA.S_mo_414931 OMA.P_mo_414931 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_414931.main := by
  refine ⟨(1 : ℝ) / 2744, by norm_num, fun δ hδ0 hδ1 => ?_⟩
  let N : ℕ → ℕ := oddPrimeSeq
  have hPrime : ∀ m, Fact (N m).Prime := fun m => ⟨oddPrimeSeq_prime m⟩
  have hNeZ : ∀ m, NeZero (N m) := oddPrimeSeq_neZero
  let E : ℕ → ℕ := fun m => Nat.ceil (Real.sqrt (N m : ℝ) * (1 + Real.log (N m : ℝ))) + 1
  let M : ℕ → ℕ := fun m => Nat.floor (δ * (N m : ℝ)) - E m
  let A : ∀ m, Finset (ZMod (N m)) := fun m => @quadBohr (N m) (M m) (hNeZ m)
  have hM_le_N : ∀ m, M m ≤ N m := by
    intro m
    have hfl : Nat.floor (δ * (N m : ℝ)) ≤ N m := by
      refine Nat.floor_le_of_le ?_
      have : δ * (N m : ℝ) ≤ 1 * (N m : ℝ) :=
        mul_le_mul_of_nonneg_right hδ1.le (Nat.cast_nonneg _)
      simpa using this
    exact (Nat.sub_le _ _).trans hfl
  have hErr_tend : Tendsto (fun m => (1 + Real.log (N m : ℝ)) / Real.sqrt (N m : ℝ))
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun m => 1000 / Real.sqrt (Real.sqrt (Real.sqrt (N m : ℝ))))
        atTop (𝓝 0) := tendsto_inv_eighth_root_atTop.comp tendsto_oddPrimeSeq_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun m => ?_) (fun m => ?_)
    · have h1 : (1 : ℝ) ≤ (N m : ℝ) := by
        have : 5 ≤ N m := oddPrimeSeq_ge_five m; exact_mod_cast (by omega : 1 ≤ N m)
      have hlog : 0 ≤ Real.log (N m : ℝ) := Real.log_nonneg h1
      positivity
    · have h1 : (1 : ℝ) ≤ (N m : ℝ) := by
        have : 5 ≤ N m := oddPrimeSeq_ge_five m; exact_mod_cast (by omega : 1 ≤ N m)
      exact one_add_log_div_sqrt_le h1
  have hCube_tend : Tendsto (fun m => (2 + Real.log (N m : ℝ)) ^ 3 / Real.sqrt (N m : ℝ))
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun m => 1000 / Real.sqrt (Real.sqrt (Real.sqrt (N m : ℝ))))
        atTop (𝓝 0) := tendsto_inv_eighth_root_atTop.comp tendsto_oddPrimeSeq_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun m => ?_) (fun m => ?_)
    · have h1 : (1 : ℝ) ≤ (N m : ℝ) := by
        have : 5 ≤ N m := oddPrimeSeq_ge_five m; exact_mod_cast (by omega : 1 ≤ N m)
      have hlog : 0 ≤ Real.log (N m : ℝ) := Real.log_nonneg h1
      positivity
    · have h1 : (1 : ℝ) ≤ (N m : ℝ) := by
        have : 5 ≤ N m := oddPrimeSeq_ge_five m; exact_mod_cast (by omega : 1 ≤ N m)
      exact two_add_log_cube_div_sqrt_le h1
  have hInvN_tend : Tendsto (fun m => (1 : ℝ) / (N m : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    exact h.comp tendsto_oddPrimeSeq_atTop
  have hE_div_N : Tendsto (fun m => (E m : ℝ) / (N m : ℝ)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun m => (1 + Real.log (N m : ℝ)) / Real.sqrt (N m : ℝ) +
        2 * ((1 : ℝ) / (N m : ℝ))) atTop (𝓝 0) := by
      simpa using hErr_tend.add (hInvN_tend.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun m => by positivity)
      (fun m => ?_)
    have hN_pos : (0 : ℝ) < (N m : ℝ) := by
      have := oddPrimeSeq_ge_five m; positivity
    have h1 : (1 : ℝ) ≤ (N m : ℝ) := by
      have : 5 ≤ N m := oddPrimeSeq_ge_five m; exact_mod_cast (by omega : 1 ≤ N m)
    have hlog : 0 ≤ Real.log (N m : ℝ) := Real.log_nonneg h1
    have hceil : (E m : ℝ) ≤ Real.sqrt (N m : ℝ) * (1 + Real.log (N m : ℝ)) + 2 := by
      have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.sqrt (N m : ℝ) * (1 + Real.log (N m : ℝ)))
      simp only [E, Nat.cast_add, Nat.cast_one]
      linarith
    have hsq : Real.sqrt (N m : ℝ) * Real.sqrt (N m : ℝ) = (N m : ℝ) := Real.mul_self_sqrt hN_pos.le
    have hsqrt_pos : 0 < Real.sqrt (N m : ℝ) := Real.sqrt_pos.mpr hN_pos
    calc (E m : ℝ) / (N m : ℝ)
        ≤ (Real.sqrt (N m : ℝ) * (1 + Real.log (N m : ℝ)) + 2) / (N m : ℝ) := by gcongr
      _ = (1 + Real.log (N m : ℝ)) / Real.sqrt (N m : ℝ) + 2 * (1 / (N m : ℝ)) := by
          field_simp [hN_pos.ne', hsqrt_pos.ne']
          nlinarith [hsq]
  have hE_lt_fl : ∃ M₀ : ℕ, ∀ m ≥ M₀, E m ≤ Nat.floor (δ * (N m : ℝ)) := by
    have hdiff : Tendsto (fun m => (E m : ℝ) / (N m : ℝ) + 1 / (N m : ℝ)) atTop (𝓝 0) := by
      simpa using hE_div_N.add hInvN_tend
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hdiff) δ hδ0
    refine ⟨M₀, fun m hm => ?_⟩
    have hlt := hM₀ m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have hN_pos : (0 : ℝ) < (N m : ℝ) := by
      have := oddPrimeSeq_ge_five m; positivity
    have hmul : (E m : ℝ) + 1 < δ * (N m : ℝ) := by
      have := (mul_lt_mul_of_pos_right hlt hN_pos)
      have heq : ((E m : ℝ) / (N m : ℝ) + 1 / (N m : ℝ)) * (N m : ℝ) = (E m : ℝ) + 1 := by
        field_simp [hN_pos.ne']
      linarith
    have hfl : δ * (N m : ℝ) - 1 < (Nat.floor (δ * (N m : ℝ)) : ℝ) := Nat.sub_one_lt_floor _
    have hleR : (E m : ℝ) ≤ (Nat.floor (δ * (N m : ℝ)) : ℝ) := by linarith
    exact_mod_cast hleR
  have hM_div_N : Tendsto (fun m => (M m : ℝ) / (N m : ℝ)) atTop (𝓝 δ) := by
    obtain ⟨M₀, hM₀⟩ := hE_lt_fl
    have hfl_tend : Tendsto (fun m => (Nat.floor (δ * (N m : ℝ)) : ℝ) / (N m : ℝ)) atTop (𝓝 δ) := by
      have hlow : Tendsto (fun m => δ - 1 / (N m : ℝ)) atTop (𝓝 δ) := by
        simpa using tendsto_const_nhds.sub hInvN_tend
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun m => ?_) (fun m => ?_)
      · have hN_pos : (0 : ℝ) < (N m : ℝ) := by
          have := oddPrimeSeq_ge_five m; positivity
        have hfl := Nat.sub_one_lt_floor (δ * (N m : ℝ))
        have h1 : (δ * (N m : ℝ) - 1) / (N m : ℝ) ≤ (Nat.floor (δ * (N m : ℝ)) : ℝ) / (N m : ℝ) := by
          gcongr
        have h2 : (δ * (N m : ℝ) - 1) / (N m : ℝ) = δ - 1 / (N m : ℝ) := by
          field_simp [hN_pos.ne']
        linarith
      · have hN_pos : (0 : ℝ) < (N m : ℝ) := by
          have := oddPrimeSeq_ge_five m; positivity
        have hfl : (Nat.floor (δ * (N m : ℝ)) : ℝ) ≤ δ * (N m : ℝ) :=
          Nat.floor_le (by positivity)
        exact (div_le_iff₀ hN_pos).mpr hfl
    have hsub_tend : Tendsto (fun m => (Nat.floor (δ * (N m : ℝ)) : ℝ) / (N m : ℝ) -
        (E m : ℝ) / (N m : ℝ)) atTop (𝓝 δ) := by
      simpa using hfl_tend.sub hE_div_N
    refine hsub_tend.congr' ?_
    filter_upwards [eventually_ge_atTop M₀] with m hm
    have hcast : (M m : ℝ) = (Nat.floor (δ * (N m : ℝ)) : ℝ) - (E m : ℝ) := by
      simp only [M, Nat.cast_sub (hM₀ m hm)]
    rw [hcast, sub_div]
  have hA_le_δN : ∃ M₀ : ℕ, ∀ m ≥ M₀, ((A m).card : ℝ) ≤ δ * (N m : ℝ) := by
    obtain ⟨M₀, hM₀⟩ := hE_lt_fl
    refine ⟨M₀, fun m hm => ?_⟩
    haveI : Fact (N m).Prime := hPrime m
    have hdiff := card_quadBohr_diff_le (oddPrimeSeq_ge_three m) (hM_le_N m)
    have hcast : (M m : ℝ) = (Nat.floor (δ * (N m : ℝ)) : ℝ) - (E m : ℝ) := by
      simp only [M, Nat.cast_sub (hM₀ m hm)]
    have hE_ge : Real.sqrt (N m : ℝ) * (1 + Real.log (N m : ℝ)) ≤ (E m : ℝ) := by
      have hc := Nat.le_ceil (Real.sqrt (N m : ℝ) * (1 + Real.log (N m : ℝ)))
      simp only [E, Nat.cast_add, Nat.cast_one]
      linarith
    have hfl : (Nat.floor (δ * (N m : ℝ)) : ℝ) ≤ δ * (N m : ℝ) :=
      Nat.floor_le (by positivity)
    have habs := (abs_le.mp hdiff).2
    change ((quadBohr (N m) (M m)).card : ℝ) ≤ δ * (N m : ℝ)
    linarith
  have hA_div_N : Tendsto (fun m => ((A m).card : ℝ) / (N m : ℝ)) atTop (𝓝 δ) := by
    have hlow : Tendsto (fun m => (M m : ℝ) / (N m : ℝ) -
        (1 + Real.log (N m : ℝ)) / Real.sqrt (N m : ℝ)) atTop (𝓝 δ) := by
      simpa using hM_div_N.sub hErr_tend
    have hhigh : Tendsto (fun m => (M m : ℝ) / (N m : ℝ) +
        (1 + Real.log (N m : ℝ)) / Real.sqrt (N m : ℝ)) atTop (𝓝 δ) := by
      simpa using hM_div_N.add hErr_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh (fun m => ?_) (fun m => ?_)
    · haveI : Fact (N m).Prime := hPrime m
      have hdiff := (abs_le.mp (card_quadBohr_diff_le (oddPrimeSeq_ge_three m) (hM_le_N m))).1
      have hN_pos : (0 : ℝ) < (N m : ℝ) := by
        have := oddPrimeSeq_ge_five m; positivity
      have hsqrt_pos : 0 < Real.sqrt (N m : ℝ) := Real.sqrt_pos.mpr hN_pos
      have hsq : Real.sqrt (N m : ℝ) * Real.sqrt (N m : ℝ) = (N m : ℝ) := Real.mul_self_sqrt hN_pos.le
      have hdiv : (Real.sqrt (N m : ℝ) * (1 + Real.log (N m : ℝ))) / (N m : ℝ) =
          (1 + Real.log (N m : ℝ)) / Real.sqrt (N m : ℝ) := by
        field_simp [hN_pos.ne', hsqrt_pos.ne']
        nlinarith [hsq]
      rw [← hdiv, ← sub_div]
      gcongr
      change (M m : ℝ) - Real.sqrt (N m : ℝ) * (1 + Real.log (N m : ℝ)) ≤
        ((quadBohr (N m) (M m)).card : ℝ)
      linarith
    · haveI : Fact (N m).Prime := hPrime m
      have hdiff := (abs_le.mp (card_quadBohr_diff_le (oddPrimeSeq_ge_three m) (hM_le_N m))).2
      have hN_pos : (0 : ℝ) < (N m : ℝ) := by
        have := oddPrimeSeq_ge_five m; positivity
      have hsqrt_pos : 0 < Real.sqrt (N m : ℝ) := Real.sqrt_pos.mpr hN_pos
      have hsq : Real.sqrt (N m : ℝ) * Real.sqrt (N m : ℝ) = (N m : ℝ) := Real.mul_self_sqrt hN_pos.le
      have hdiv : (Real.sqrt (N m : ℝ) * (1 + Real.log (N m : ℝ))) / (N m : ℝ) =
          (1 + Real.log (N m : ℝ)) / Real.sqrt (N m : ℝ) := by
        field_simp [hN_pos.ne', hsqrt_pos.ne']
        nlinarith [hsq]
      rw [← hdiv, ← add_div]
      gcongr
      change ((quadBohr (N m) (M m)).card : ℝ) ≤
        (M m : ℝ) + Real.sqrt (N m : ℝ) * (1 + Real.log (N m : ℝ))
      linarith
  have hFour : ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ ξ : ZMod (N m), ξ ≠ 0 →
      ‖fourierCoeff (N m) (A m) ξ‖ < ε := by
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hErr_tend) ε hε
    refine ⟨M₀, fun m hm ξ hξ => ?_⟩
    haveI : Fact (N m).Prime := hPrime m
    have hlt := hM₀ m hm
    have h1 : (1 : ℝ) ≤ (N m : ℝ) := by
      have : 5 ≤ N m := oddPrimeSeq_ge_five m; exact_mod_cast (by omega : 1 ≤ N m)
    have hlog : 0 ≤ Real.log (N m : ℝ) := Real.log_nonneg h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact (fourierCoeff_quadBohr_bound (oddPrimeSeq_ge_three m) (hM_le_N m) hξ).trans_lt hlt
  have h4AP : ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ m ≥ M₀,
      ((1 : ℝ) / 2744 * δ ^ 3 - ε) * (N m : ℝ) ^ 2 ≤ (count4AP (N m) (A m) : ℝ) := by
    intro ε hε
    let L : ℕ → ℕ := fun m => M m / 14
    have hL_div_N : Tendsto (fun m => (L m : ℝ) / (N m : ℝ)) atTop (𝓝 (δ / 14)) := by
      have hlow : Tendsto (fun m => (M m : ℝ) / (N m : ℝ) / 14 - 1 / (N m : ℝ))
          atTop (𝓝 (δ / 14)) := by
        simpa using (hM_div_N.div_const 14).sub hInvN_tend
      have hhigh : Tendsto (fun m => (M m : ℝ) / (N m : ℝ) / 14) atTop (𝓝 (δ / 14)) :=
        hM_div_N.div_const 14
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh (fun m => ?_) (fun m => ?_)
      · have hN_pos : (0 : ℝ) < (N m : ℝ) := by
          have := oddPrimeSeq_ge_five m; positivity
        have hdiv_ge : (M m : ℝ) - 14 ≤ 14 * (L m : ℝ) := by
          have h1 : M m < 14 * (L m + 1) := by
            have := Nat.lt_div_mul_add (a := M m) (b := 14) (by norm_num)
            linarith [show (M m / 14 + 1) * 14 = 14 * (L m + 1) by ring]
          have h2 : (M m : ℝ) < 14 * ((L m : ℝ) + 1) := by exact_mod_cast h1
          linarith
        have hdiv_ge' : (M m : ℝ) / 14 - 1 ≤ (L m : ℝ) := by linarith
        have hdiv_N : ((M m : ℝ) / 14 - 1) / (N m : ℝ) ≤ (L m : ℝ) / (N m : ℝ) := by gcongr
        have heq : ((M m : ℝ) / 14 - 1) / (N m : ℝ) = (M m : ℝ) / (N m : ℝ) / 14 - 1 / (N m : ℝ) := by
          field_simp [hN_pos.ne']
        linarith
      · have hN_pos : (0 : ℝ) < (N m : ℝ) := by
          have := oddPrimeSeq_ge_five m; positivity
        have hmul : 14 * L m ≤ M m := Nat.mul_div_le (M m) 14
        have hmulR : 14 * (L m : ℝ) ≤ (M m : ℝ) := by exact_mod_cast hmul
        have hle : (L m : ℝ) ≤ (M m : ℝ) / 14 := by linarith
        calc (L m : ℝ) / (N m : ℝ) ≤ ((M m : ℝ) / 14) / (N m : ℝ) := by gcongr
          _ = (M m : ℝ) / (N m : ℝ) / 14 := by ring
    have hL3_tend : Tendsto (fun m => ((L m : ℝ) / (N m : ℝ)) ^ 3) atTop
        (𝓝 ((1 : ℝ) / 2744 * δ ^ 3)) := by
      have hc : (δ / 14) ^ 3 = (1 : ℝ) / 2744 * δ ^ 3 := by ring
      rw [← hc]
      exact hL_div_N.pow 3
    have htot_err : Tendsto (fun m => 3 * ((2 + Real.log (N m : ℝ)) ^ 3 / Real.sqrt (N m : ℝ)))
        atTop (𝓝 0) := by
      simpa using hCube_tend.const_mul 3
    have hcomb : Tendsto (fun m => ((L m : ℝ) / (N m : ℝ)) ^ 3 -
        3 * ((2 + Real.log (N m : ℝ)) ^ 3 / Real.sqrt (N m : ℝ))) atTop
        (𝓝 ((1 : ℝ) / 2744 * δ ^ 3)) := by
      simpa using hL3_tend.sub htot_err
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hcomb) ε hε
    refine ⟨M₀, fun m hm => ?_⟩
    haveI : Fact (N m).Prime := hPrime m
    have hN_pos : (0 : ℝ) < (N m : ℝ) := by
      have := oddPrimeSeq_ge_five m; positivity
    have h1 : (1 : ℝ) ≤ (N m : ℝ) := by
      have : 5 ≤ N m := oddPrimeSeq_ge_five m; exact_mod_cast (by omega : 1 ≤ N m)
    have hlog : 0 ≤ Real.log (N m : ℝ) := Real.log_nonneg h1
    have hL_le_N : L m ≤ N m := (Nat.div_le_self (M m) 14).trans (hM_le_N m)
    have hlow := countTriple_lower_bound (oddPrimeSeq_ge_three m) hL_le_N
    have hinc : (countTriple (N m) (L m) : ℝ) ≤ (count4AP (N m) (A m) : ℝ) := by
      exact_mod_cast @countTriple_le_count4AP (N m) (M m) (hNeZ m)
    have hsqrt_ge1 : 1 ≤ Real.sqrt (N m : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
    have h2log_ge1 : 1 ≤ 2 + Real.log (N m : ℝ) := by linarith
    have herr_cmp : (N m : ℝ) * (2 + Real.log (N m : ℝ)) ^ 3 +
          (N m : ℝ) * Real.sqrt (N m : ℝ) * (1 + Real.log (N m : ℝ)) +
          (N m : ℝ) * Real.sqrt (N m : ℝ) * (2 + Real.log (N m : ℝ)) ^ 2 ≤
        3 * ((2 + Real.log (N m : ℝ)) ^ 3 / Real.sqrt (N m : ℝ)) * (N m : ℝ) ^ 2 := by
      have hsq : Real.sqrt (N m : ℝ) * Real.sqrt (N m : ℝ) = (N m : ℝ) :=
        Real.mul_self_sqrt hN_pos.le
      have hsqrt_pos : 0 < Real.sqrt (N m : ℝ) := Real.sqrt_pos.mpr hN_pos
      have hrhs : 3 * ((2 + Real.log (N m : ℝ)) ^ 3 / Real.sqrt (N m : ℝ)) * (N m : ℝ) ^ 2 =
          3 * ((N m : ℝ) * Real.sqrt (N m : ℝ) * (2 + Real.log (N m : ℝ)) ^ 3) := by
        field_simp [hsqrt_pos.ne']
        nlinarith [hsq]
      rw [hrhs]
      have ha : (N m : ℝ) * (2 + Real.log (N m : ℝ)) ^ 3 ≤
          (N m : ℝ) * Real.sqrt (N m : ℝ) * (2 + Real.log (N m : ℝ)) ^ 3 := by
        have hnn : 0 ≤ (N m : ℝ) * (2 + Real.log (N m : ℝ)) ^ 3 := by positivity
        nlinarith
      have hb : (N m : ℝ) * Real.sqrt (N m : ℝ) * (1 + Real.log (N m : ℝ)) ≤
          (N m : ℝ) * Real.sqrt (N m : ℝ) * (2 + Real.log (N m : ℝ)) ^ 3 := by
        have : 1 + Real.log (N m : ℝ) ≤ (2 + Real.log (N m : ℝ)) ^ 3 := by nlinarith
        gcongr
      have hc : (N m : ℝ) * Real.sqrt (N m : ℝ) * (2 + Real.log (N m : ℝ)) ^ 2 ≤
          (N m : ℝ) * Real.sqrt (N m : ℝ) * (2 + Real.log (N m : ℝ)) ^ 3 := by
        have : (2 + Real.log (N m : ℝ)) ^ 2 ≤ (2 + Real.log (N m : ℝ)) ^ 3 := by nlinarith
        gcongr
      linarith
    have hlt := hM₀ m hm
    rw [Real.dist_eq] at hlt
    have hge_eps : (1 : ℝ) / 2744 * δ ^ 3 - ε ≤
        ((L m : ℝ) / (N m : ℝ)) ^ 3 -
          3 * ((2 + Real.log (N m : ℝ)) ^ 3 / Real.sqrt (N m : ℝ)) := by
      linarith [(abs_lt.mp hlt).1]
    have hmul_N2 : ((1 : ℝ) / 2744 * δ ^ 3 - ε) * (N m : ℝ) ^ 2 ≤
        (((L m : ℝ) / (N m : ℝ)) ^ 3 -
          3 * ((2 + Real.log (N m : ℝ)) ^ 3 / Real.sqrt (N m : ℝ))) * (N m : ℝ) ^ 2 := by
      gcongr
    have hL3_eq : ((L m : ℝ) / (N m : ℝ)) ^ 3 * (N m : ℝ) ^ 2 = (L m : ℝ) ^ 3 / (N m : ℝ) := by
      field_simp [hN_pos.ne']
    rw [sub_mul (((L m : ℝ) / (N m : ℝ)) ^ 3), hL3_eq] at hmul_N2
    linarith
  refine ⟨N, hNeZ, A, oddPrimeSeq_strictMono, hA_le_δN, hA_div_N, hFour, h4AP, ?_⟩
  intro hδlt
  have hgap : 0 < ((1 : ℝ) / 2744 * δ ^ 3 - δ ^ 4) / 2 := by
    have h1 : δ ^ 4 < (1 : ℝ) / 2744 * δ ^ 3 := by
      calc δ ^ 4 = δ * δ ^ 3 := by ring
        _ < (1 : ℝ) / 2744 * δ ^ 3 := by gcongr
    linarith
  obtain ⟨M₀, hM₀⟩ := h4AP (((1 : ℝ) / 2744 * δ ^ 3 - δ ^ 4) / 2) hgap
  refine ⟨M₀, fun m hm => ?_⟩
  have hN_pos : (0 : ℝ) < (N m : ℝ) := by
    have := oddPrimeSeq_ge_five m; positivity
  have hge := hM₀ m hm
  have hstrict : δ ^ 4 < (1 : ℝ) / 2744 * δ ^ 3 - ((1 : ℝ) / 2744 * δ ^ 3 - δ ^ 4) / 2 := by
    linarith
  have hmul : δ ^ 4 * (N m : ℝ) ^ 2 <
      ((1 : ℝ) / 2744 * δ ^ 3 - ((1 : ℝ) / 2744 * δ ^ 3 - δ ^ 4) / 2) * (N m : ℝ) ^ 2 := by
    gcongr
  linarith
