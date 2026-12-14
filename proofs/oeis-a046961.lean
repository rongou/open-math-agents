import OMAStatements.S_oeis_a046961
import Mathlib

namespace OMA.OEIS_A046961

open OMA.S_oeis_a046961

/-!
## 1. Termwise differentiation of `besselJ0`, the harmonic series `q24`, and `besselY0`
-/

private noncomputable def q0 (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * (x / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2)

private noncomputable def q1 (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * x ^ (2 * k + 1) /
    (2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))

private noncomputable def q2 (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * (2 * (k : ℝ) + 1) * x ^ (2 * k) /
    (2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))

private noncomputable def q3 (k : ℕ) (x : ℝ) : ℝ :=
  match k with
  | 0 => 0
  | m + 1 => q1 m x

private noncomputable def q4 (x : ℝ) : ℝ := ∑' k : ℕ, q1 k x

private noncomputable def q5 (x : ℝ) : ℝ := ∑' k : ℕ, q2 k x

private lemma q6 (x : ℝ) : besselJ0 x = ∑' k : ℕ, q0 k x := rfl

private lemma q7 (k : ℕ) (x : ℝ) :
    q0 k x = (-1 : ℝ) ^ k * x ^ (2 * k) / ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2) := by
  unfold q0
  have h4 : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by
    rw [pow_mul]
    norm_num
  rw [div_pow, h4]
  ring

private lemma q8 (k : ℕ) (x : ℝ) : HasDerivAt (q0 k) (q3 k x) x := by
  cases k with
  | zero =>
    have hconst : q0 0 = fun _ => (1 : ℝ) := by
      ext y
      simp [q0]
    rw [hconst]
    simpa [q3] using hasDerivAt_const x (1 : ℝ)
  | succ m =>
    have hfun : q0 (m + 1) = fun y =>
        ((-1 : ℝ) ^ (m + 1) / ((4 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) ^ 2)) *
          y ^ (2 * (m + 1)) := by
      ext y
      rw [q7]
      ring
    rw [hfun]
    have hpow : HasDerivAt (fun y : ℝ => y ^ (2 * (m + 1)))
        (((2 * (m + 1) : ℕ) : ℝ) * x ^ (2 * (m + 1) - 1)) x := hasDerivAt_pow (2 * (m + 1)) x
    have hmul := hpow.const_mul
      ((-1 : ℝ) ^ (m + 1) / ((4 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) ^ 2))
    refine hmul.congr_deriv ?_
    simp only [q3, q1]
    have hfac : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hm1 : (Nat.factorial (m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
    have hexp : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hexp, pow_succ]
    push_cast
    rw [hfac] at hm1 ⊢
    field_simp
    ring

private lemma q9 (k : ℕ) (x : ℝ) : HasDerivAt (q1 k) (q2 k x) x := by
  have hfun : q1 k = fun y =>
      ((-1 : ℝ) ^ (k + 1) /
        (2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))) *
        y ^ (2 * k + 1) := by
    ext y
    unfold q1
    ring
  rw [hfun]
  have hpow : HasDerivAt (fun y : ℝ => y ^ (2 * k + 1))
      (((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k + 1 - 1)) x := hasDerivAt_pow (2 * k + 1) x
  have hmul := hpow.const_mul
    ((-1 : ℝ) ^ (k + 1) /
      (2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)))
  refine hmul.congr_deriv ?_
  unfold q2
  have hexp : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hexp]
  push_cast
  ring

private lemma q10 (k : ℕ) (x : ℝ) :
    ‖q0 k x‖ ≤ (x ^ 2) ^ k / (Nat.factorial k : ℝ) := by
  rw [q7, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_pow]
  have hfacpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hden : (0 : ℝ) < (4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2 := by positivity
  rw [abs_of_pos hden]
  have hpow : |x| ^ (2 * k) = (x ^ 2) ^ k := by
    rw [pow_mul, sq_abs]
  rw [hpow]
  have hfac1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hden_ge : (Nat.factorial k : ℝ) ≤ (4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2 := by
    have q21 : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 := by nlinarith
    nlinarith
  exact div_le_div_of_nonneg_left (by positivity) hfacpos hden_ge

private lemma q11 (k : ℕ) (x : ℝ) :
    ‖q1 k x‖ ≤ |x| * ((x ^ 2) ^ k / (Nat.factorial k : ℝ)) := by
  unfold q1
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
  have hfacpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hden : (0 : ℝ) < 2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
    positivity
  rw [abs_of_pos hden]
  have hpow : |x| ^ (2 * k + 1) = |x| * (x ^ 2) ^ k := by
    rw [pow_succ, pow_mul, sq_abs, mul_comm]
  rw [hpow, mul_div_assoc]
  have hfac1ge : (1 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k + 1)
  have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hden_ge : (Nat.factorial k : ℝ) ≤
      2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
    have q21 : (Nat.factorial k : ℝ) ≤ 2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) := by nlinarith
    nlinarith
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) hfacpos hden_ge) (abs_nonneg x)

private lemma q12 (k : ℕ) (x : ℝ) :
    ‖q2 k x‖ ≤ (x ^ 2) ^ k / (Nat.factorial k : ℝ) := by
  unfold q2
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_pow]
  have h2k1 : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 := by positivity
  rw [abs_of_nonneg h2k1]
  have hfacpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hden : (0 : ℝ) < 2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
    positivity
  rw [abs_of_pos hden]
  have hpow : |x| ^ (2 * k) = (x ^ 2) ^ k := by
    rw [pow_mul, sq_abs]
  rw [hpow]
  have hfac_eq : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  rw [div_le_div_iff₀ hden hfacpos]
  have hnum : (2 * (k : ℝ) + 1) * (Nat.factorial k : ℝ) ≤
      2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
    rw [hfac_eq]
    have q21 : 2 * (k : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by linarith
    have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have ha : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) * (Nat.factorial k : ℝ) :=
      le_mul_of_one_le_right hk1 hfac_ge1
    have q22 : 2 * ((k : ℝ) + 1) ≤ 2 * (4 : ℝ) ^ k * (((k : ℝ) + 1) * (Nat.factorial k : ℝ)) := by
      nlinarith
    nlinarith
  have hxk : 0 ≤ (x ^ 2) ^ k := by positivity
  nlinarith

private lemma q13 (x : ℝ) : Summable (fun k => q0 k x) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial (x ^ 2)) (fun k => q10 k x)

private lemma q14 (x : ℝ) : Summable (fun k => q1 k x) :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial (x ^ 2)).mul_left |x|)
    (fun k => q11 k x)

private lemma q15 (x : ℝ) : Summable (fun k => q2 k x) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial (x ^ 2)) (fun k => q12 k x)

private lemma q16 (x : ℝ) : HasDerivAt besselJ0 (q4 x) x := by
  set R : ℝ := |x| + 1
  have hRpos : 0 < R := by
    have : 0 ≤ |x| := abs_nonneg x
    linarith
  let t : Set ℝ := Set.Ioo (-R) R
  have h0_mem : (0 : ℝ) ∈ t := ⟨by linarith, by linarith⟩
  have hx_mem : x ∈ t := by
    have q21 : -|x| ≤ x := neg_abs_le x
    have q22 : x ≤ |x| := le_abs_self x
    exact ⟨by linarith, by linarith⟩
  let u : ℕ → ℝ := fun k =>
    match k with
    | 0 => 0
    | m + 1 => R * ((R ^ 2) ^ m / (Nat.factorial m : ℝ))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_pow_div_factorial (R ^ 2)).mul_left R
  have hbound : ∀ k y, y ∈ t → ‖q3 k y‖ ≤ u k := by
    intro k y hy
    have hyR : |y| ≤ R := abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    cases k with
    | zero =>
      simp [q3, u]
    | succ m =>
      simp only [q3, u]
      have q21 := q11 m y
      have hysq : y ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs y]
        exact pow_le_pow_left₀ (abs_nonneg y) hyR 2
      have hpow : (y ^ 2) ^ m ≤ (R ^ 2) ^ m := pow_le_pow_left₀ (sq_nonneg y) hysq m
      exact q21.trans (mul_le_mul hyR (div_le_div_of_nonneg_right hpow (by positivity))
        (by positivity) (le_of_lt hRpos))
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => q8 k y) hbound h0_mem (q13 0) hx_mem
  have htsum : (∑' k : ℕ, q3 k x) = q4 x := by
    have hsum' : Summable (fun k => q3 k x) :=
      Summable.of_norm_bounded hu (fun k => hbound k x hx_mem)
    rw [hsum'.tsum_eq_zero_add]
    simp [q3, q4]
  rw [htsum] at hd
  exact hd

private lemma q17 (x : ℝ) : HasDerivAt q4 (q5 x) x := by
  set R : ℝ := |x| + 1
  have hRpos : 0 < R := by
    have : 0 ≤ |x| := abs_nonneg x
    linarith
  let t : Set ℝ := Set.Ioo (-R) R
  have h0_mem : (0 : ℝ) ∈ t := ⟨by linarith, by linarith⟩
  have hx_mem : x ∈ t := by
    have q21 : -|x| ≤ x := neg_abs_le x
    have q22 : x ≤ |x| := le_abs_self x
    exact ⟨by linarith, by linarith⟩
  let u : ℕ → ℝ := fun k => (R ^ 2) ^ k / (Nat.factorial k : ℝ)
  have hu : Summable u := Real.summable_pow_div_factorial (R ^ 2)
  have hbound : ∀ k y, y ∈ t → ‖q2 k y‖ ≤ u k := by
    intro k y hy
    have hyR : |y| ≤ R := abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have hysq : y ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ (abs_nonneg y) hyR 2
    have hpow : (y ^ 2) ^ k ≤ (R ^ 2) ^ k := pow_le_pow_left₀ (sq_nonneg y) hysq k
    exact (q12 k y).trans (div_le_div_of_nonneg_right hpow (by positivity))
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => q9 k y) hbound h0_mem (q14 0) hx_mem

private lemma q18 (k : ℕ) (x : ℝ) :
    x * q2 k x + q1 k x + x * q0 k x = 0 := by
  rw [q7]
  unfold q1 q2
  have hfac : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk1 : (Nat.factorial (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
  rw [hfac] at hk1 ⊢
  rw [pow_succ (-1 : ℝ), pow_succ x]
  field_simp
  ring

private lemma q19 (x : ℝ) :
    x * q5 x + q4 x + x * besselJ0 x = 0 := by
  have hs0 := (q13 x).mul_left x
  have hs1 := q14 x
  have hs2 := (q15 x).mul_left x
  rw [q6, q4, q5, ← tsum_mul_left, ← tsum_mul_left,
    ← (hs2.tsum_add hs1), ← ((hs2.add hs1).tsum_add hs0)]
  simp [q18]

private noncomputable def q20 (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * (harmonic k : ℝ) * (x / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2)

private noncomputable def q21 (k : ℕ) (x : ℝ) : ℝ :=
  (harmonic (k + 1) : ℝ) * q1 k x

private noncomputable def q22 (k : ℕ) (x : ℝ) : ℝ :=
  (harmonic (k + 1) : ℝ) * q2 k x

private noncomputable def q23 (k : ℕ) (x : ℝ) : ℝ :=
  match k with
  | 0 => 0
  | m + 1 => q21 m x

private noncomputable def q24 (x : ℝ) : ℝ := ∑' k : ℕ, q20 k x

private noncomputable def q25 (x : ℝ) : ℝ := ∑' k : ℕ, q21 k x

private noncomputable def q26 (x : ℝ) : ℝ := ∑' k : ℕ, q22 k x

private lemma q27 (k : ℕ) (x : ℝ) : q20 k x = (harmonic k : ℝ) * q0 k x := by
  unfold q20 q0
  ring

private lemma q28 (k : ℕ) : (0 : ℝ) ≤ (harmonic k : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ]
    push_cast
    positivity

private lemma q29 (k : ℕ) : (harmonic k : ℝ) ≤ (k : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ]
    push_cast
    have hinv : ((m : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith

private lemma q30 (k : ℕ) :
    (harmonic k : ℝ) ≤ (Nat.factorial k : ℝ) :=
  (q29 k).trans (by exact_mod_cast Nat.self_le_factorial k)

private lemma q31 (k : ℕ) : (k : ℝ) + 1 ≤ (4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma q32 (k : ℕ) (x : ℝ) : HasDerivAt (q20 k) (q23 k x) x := by
  have hfun : q20 k = fun y => (harmonic k : ℝ) * q0 k y := funext (q27 k)
  rw [hfun]
  refine ((q8 k x).const_mul (harmonic k : ℝ)).congr_deriv ?_
  cases k <;> simp [q3, q23, q21]

private lemma q33 (k : ℕ) (x : ℝ) : HasDerivAt (q21 k) (q22 k x) x :=
  (q9 k x).const_mul (harmonic (k + 1) : ℝ)

private lemma q34 (k : ℕ) (x : ℝ) :
    ‖q20 k x‖ ≤ (x ^ 2) ^ k / (Nat.factorial k : ℝ) := by
  rw [q27, q7, Real.norm_eq_abs, abs_mul, abs_of_nonneg (q28 k),
    abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
  have hfacpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hden : (0 : ℝ) < (4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2 := by positivity
  rw [abs_of_pos hden]
  have hpow : |x| ^ (2 * k) = (x ^ 2) ^ k := by
    rw [pow_mul, sq_abs]
  rw [hpow, ← mul_div_assoc, div_le_div_iff₀ hden hfacpos]
  have hh : (harmonic k : ℝ) ≤ (Nat.factorial k : ℝ) := q30 k
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hxk : 0 ≤ (x ^ 2) ^ k := by positivity
  have hcoef : (harmonic k : ℝ) * (Nat.factorial k : ℝ) ≤
      (4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2 := by
    have q21 : (harmonic k : ℝ) * (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 := by
      nlinarith [q28 k]
    nlinarith
  nlinarith

private lemma q35 (k : ℕ) (x : ℝ) :
    ‖q21 k x‖ ≤ |x| * ((x ^ 2) ^ k / (Nat.factorial k : ℝ)) := by
  unfold q21 q1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (q28 (k + 1)),
    abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
  have hfacpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hden : (0 : ℝ) < 2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
    positivity
  rw [abs_of_pos hden]
  have hpow : |x| ^ (2 * k + 1) = |x| * (x ^ 2) ^ k := by
    rw [pow_succ, pow_mul, sq_abs, mul_comm]
  have hlhs : (harmonic (k + 1) : ℝ) * (|x| ^ (2 * k + 1) /
      (2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))) =
      |x| * ((harmonic (k + 1) : ℝ) * (x ^ 2) ^ k /
        (2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))) := by
    rw [hpow]
    ring
  rw [hlhs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg x)
  rw [div_le_div_iff₀ hden hfacpos]
  have hh : (harmonic (k + 1) : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) :=
    q30 (k + 1)
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hxk : 0 ≤ (x ^ 2) ^ k := by positivity
  have hcoef : (harmonic (k + 1) : ℝ) * (Nat.factorial k : ℝ) ≤
      2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
    have q21 : (harmonic (k + 1) : ℝ) * (Nat.factorial k : ℝ) ≤
        (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
      nlinarith [q28 (k + 1)]
    have q22 : (0 : ℝ) ≤ (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) := by positivity
    nlinarith
  nlinarith

private lemma q36 (k : ℕ) (x : ℝ) :
    ‖q22 k x‖ ≤ (x ^ 2) ^ k / (Nat.factorial k : ℝ) := by
  unfold q22 q2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (q28 (k + 1)),
    abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
  have h2k1 : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 := by positivity
  rw [abs_of_nonneg h2k1]
  have hfacpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hden : (0 : ℝ) < 2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
    positivity
  rw [abs_of_pos hden]
  have hpow : |x| ^ (2 * k) = (x ^ 2) ^ k := by
    rw [pow_mul, sq_abs]
  rw [hpow, ← mul_div_assoc, div_le_div_iff₀ hden hfacpos]
  have hfac_eq : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hh : (harmonic (k + 1) : ℝ) ≤ (k : ℝ) + 1 := by
    simpa using q29 (k + 1)
  have h4 : (k : ℝ) + 1 ≤ (4 : ℝ) ^ k := q31 k
  have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hxk : 0 ≤ (x ^ 2) ^ k := by positivity
  have hcoef : (harmonic (k + 1) : ℝ) * (2 * (k : ℝ) + 1) ≤
      2 * (4 : ℝ) ^ k * (Nat.factorial (k + 1) : ℝ) := by
    rw [hfac_eq]
    have q21 : (harmonic (k + 1) : ℝ) * (2 * (k : ℝ) + 1) ≤ ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1)) := by
      have q22 : 2 * (k : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by linarith
      exact mul_le_mul hh q22 h2k1 (by positivity)
    have q22 : ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1)) ≤ 2 * (4 : ℝ) ^ k * ((k : ℝ) + 1) := by
      have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      nlinarith
    have h3 : 2 * (4 : ℝ) ^ k * ((k : ℝ) + 1) ≤
        2 * (4 : ℝ) ^ k * (((k : ℝ) + 1) * (Nat.factorial k : ℝ)) := by
      have ha : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) * (Nat.factorial k : ℝ) :=
        le_mul_of_one_le_right (by positivity) hfac_ge1
      nlinarith [show (0 : ℝ) ≤ 2 * (4 : ℝ) ^ k by positivity]
    exact q21.trans (q22.trans h3)
  have hmul : (harmonic (k + 1) : ℝ) * ((2 * (k : ℝ) + 1) * (x ^ 2) ^ k) * (Nat.factorial k : ℝ) ≤
      (x ^ 2) ^ k * (2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)) := by
    have hstep : (harmonic (k + 1) : ℝ) * (2 * (k : ℝ) + 1) * ((x ^ 2) ^ k * (Nat.factorial k : ℝ)) ≤
        (2 * (4 : ℝ) ^ k * (Nat.factorial (k + 1) : ℝ)) * ((x ^ 2) ^ k * (Nat.factorial k : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    linarith
  exact hmul

private lemma q37 (x : ℝ) : Summable (fun k => q20 k x) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial (x ^ 2)) (fun k => q34 k x)

private lemma q38 (x : ℝ) : Summable (fun k => q21 k x) :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial (x ^ 2)).mul_left |x|)
    (fun k => q35 k x)

private lemma q39 (x : ℝ) : Summable (fun k => q22 k x) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial (x ^ 2)) (fun k => q36 k x)

private lemma q40 (x : ℝ) : HasDerivAt q24 (q25 x) x := by
  set R : ℝ := |x| + 1
  have hRpos : 0 < R := by
    have : 0 ≤ |x| := abs_nonneg x
    linarith
  let t : Set ℝ := Set.Ioo (-R) R
  have h0_mem : (0 : ℝ) ∈ t := ⟨by linarith, by linarith⟩
  have hx_mem : x ∈ t := by
    have q21 : -|x| ≤ x := neg_abs_le x
    have q22 : x ≤ |x| := le_abs_self x
    exact ⟨by linarith, by linarith⟩
  let u : ℕ → ℝ := fun k =>
    match k with
    | 0 => 0
    | m + 1 => R * ((R ^ 2) ^ m / (Nat.factorial m : ℝ))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_pow_div_factorial (R ^ 2)).mul_left R
  have hbound : ∀ k y, y ∈ t → ‖q23 k y‖ ≤ u k := by
    intro k y hy
    have hyR : |y| ≤ R := abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    cases k with
    | zero =>
      simp [q23, u]
    | succ m =>
      simp only [q23, u]
      have q21 := q35 m y
      have hysq : y ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs y]
        exact pow_le_pow_left₀ (abs_nonneg y) hyR 2
      have hpow : (y ^ 2) ^ m ≤ (R ^ 2) ^ m := pow_le_pow_left₀ (sq_nonneg y) hysq m
      exact q21.trans (mul_le_mul hyR (div_le_div_of_nonneg_right hpow (by positivity))
        (by positivity) (le_of_lt hRpos))
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => q32 k y) hbound h0_mem (q37 0) hx_mem
  have htsum : (∑' k : ℕ, q23 k x) = q25 x := by
    have hsum' : Summable (fun k => q23 k x) :=
      Summable.of_norm_bounded hu (fun k => hbound k x hx_mem)
    rw [hsum'.tsum_eq_zero_add]
    simp [q23, q25]
  rw [htsum] at hd
  exact hd

private lemma q41 (x : ℝ) : HasDerivAt q25 (q26 x) x := by
  set R : ℝ := |x| + 1
  have hRpos : 0 < R := by
    have : 0 ≤ |x| := abs_nonneg x
    linarith
  let t : Set ℝ := Set.Ioo (-R) R
  have h0_mem : (0 : ℝ) ∈ t := ⟨by linarith, by linarith⟩
  have hx_mem : x ∈ t := by
    have q21 : -|x| ≤ x := neg_abs_le x
    have q22 : x ≤ |x| := le_abs_self x
    exact ⟨by linarith, by linarith⟩
  let u : ℕ → ℝ := fun k => (R ^ 2) ^ k / (Nat.factorial k : ℝ)
  have hu : Summable u := Real.summable_pow_div_factorial (R ^ 2)
  have hbound : ∀ k y, y ∈ t → ‖q22 k y‖ ≤ u k := by
    intro k y hy
    have hyR : |y| ≤ R := abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have hysq : y ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ (abs_nonneg y) hyR 2
    have hpow : (y ^ 2) ^ k ≤ (R ^ 2) ^ k := pow_le_pow_left₀ (sq_nonneg y) hysq k
    exact (q36 k y).trans (div_le_div_of_nonneg_right hpow (by positivity))
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => q33 k y) hbound h0_mem (q38 0) hx_mem

private lemma q42 (x : ℝ) :
    x * q26 x + q25 x + x * q24 x = 2 * q4 x := by
  have hs0 := (q37 x).mul_left x
  have hs1 := q38 x
  have hs2 := (q39 x).mul_left x
  rw [q24, q25, q26, q4, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← (hs2.tsum_add hs1), ← ((hs2.add hs1).tsum_add hs0)]
  congr 1
  ext k
  rw [q27]
  unfold q21 q22
  have hJ := q18 k x
  have hharm : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + ((k : ℝ) + 1)⁻¹ := by
    rw [harmonic_succ]
    push_cast
    ring
  have hsplit : x * ((harmonic (k + 1) : ℝ) * q2 k x) + (harmonic (k + 1) : ℝ) * q1 k x +
      x * ((harmonic k : ℝ) * q0 k x) =
      (harmonic (k + 1) : ℝ) * (x * q2 k x + q1 k x + x * q0 k x) -
        ((k : ℝ) + 1)⁻¹ * (x * q0 k x) := by
    rw [hharm]
    ring
  rw [hsplit, hJ, mul_zero, zero_sub, q7]
  unfold q1
  have hfac : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk1 : (Nat.factorial (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkp1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
  rw [hfac] at hk1 ⊢
  rw [pow_succ (-1 : ℝ), pow_succ x]
  field_simp

private lemma q43 (x : ℝ) :
    besselY0 x =
      (2 / Real.pi) *
        ((Real.log (x / 2) + Real.eulerMascheroniConstant) * besselJ0 x - q24 x) := rfl

private noncomputable def q44 (x : ℝ) : ℝ :=
  (2 / Real.pi) *
    (x⁻¹ * besselJ0 x +
      (Real.log (x / 2) + Real.eulerMascheroniConstant) * q4 x - q25 x)

private noncomputable def q45 (x : ℝ) : ℝ :=
  (2 / Real.pi) *
    (-(x ^ 2)⁻¹ * besselJ0 x + 2 * x⁻¹ * q4 x +
      (Real.log (x / 2) + Real.eulerMascheroniConstant) * q5 x - q26 x)

private lemma q46 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log (y / 2) + Real.eulerMascheroniConstant) x⁻¹ x := by
  have hdiv : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x :=
    (hasDerivAt_id x).div_const 2
  have hlog : HasDerivAt (fun y : ℝ => Real.log (y / 2)) ((1 / 2) / (x / 2)) x :=
    hdiv.log (by positivity)
  refine (hlog.add_const Real.eulerMascheroniConstant).congr_deriv ?_
  have hx_ne : x ≠ 0 := hx.ne'
  field_simp

private lemma q47 {x : ℝ} (hx : 0 < x) :
    HasDerivAt besselY0 (q44 x) x := by
  have hfun : besselY0 = fun y =>
      (2 / Real.pi) *
        ((Real.log (y / 2) + Real.eulerMascheroniConstant) * besselJ0 y - q24 y) := rfl
  rw [hfun]
  have q21 := (q46 hx).mul (q16 x)
  have q22 := q21.sub (q40 x)
  exact q22.const_mul (2 / Real.pi)

private lemma q48 {x : ℝ} (hx : 0 < x) :
    HasDerivAt q44 (q45 x) x := by
  have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.ne'
  have q21 := hinv.mul (q16 x)
  have q22 := (q46 hx).mul (q17 x)
  have h3 := (q21.add q22).sub (q41 x)
  refine (h3.const_mul (2 / Real.pi)).congr_deriv ?_
  unfold q45
  ring

private lemma q49 {x : ℝ} (hx : 0 < x) :
    x * q45 x + q44 x + x * besselY0 x = 0 := by
  rw [q43]
  unfold q44 q45
  have hJ := q19 x
  have hS := q42 x
  have hx_ne : x ≠ 0 := hx.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  linear_combination
    2 * (Real.log (x / 2) + Real.eulerMascheroniConstant) * x * hJ - 2 * x * hS

private lemma q50 : (2 : ℝ) / 3 ≤ besselJ0 1 ∧ besselJ0 1 ≤ 5 / 6 := by
  have hgeom1 : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1)) := by
    have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    exact (summable_nat_add_iff 1).mpr h
  have hgeom2 : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 2)) := by
    have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    exact (summable_nat_add_iff 2).mpr h
  have hle_any : ∀ m : ℕ, ‖q0 m 1‖ ≤ (1 / 4 : ℝ) ^ m := by
    intro m
    rw [q7, one_pow, mul_one, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow]
    have hden : (0 : ℝ) < (4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2 := by positivity
    rw [abs_of_pos hden, one_div, one_div, inv_pow]
    have hfac1 : (1 : ℝ) ≤ (Nat.factorial m : ℝ) ^ 2 := by
      have q21 : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
      nlinarith
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
    rw [inv_le_inv₀ hden h4pos]
    exact le_mul_of_one_le_right (le_of_lt h4pos) hfac1
  have hgeom_val : (∑' k : ℕ, (1 / 4 : ℝ) ^ k) = 4 / 3 := by
    have hsum : (∑' k : ℕ, (1 / 4 : ℝ) ^ k) = (1 - 1 / 4 : ℝ)⁻¹ :=
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)
    rw [hsum]
    norm_num
  constructor
  · rw [q6, (q13 1).tsum_eq_zero_add]
    have hg00 : q0 0 1 = 1 := by simp [q0]
    rw [hg00]
    have hsum_norm : ‖∑' k : ℕ, q0 (k + 1) 1‖ ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) :=
      (norm_tsum_le_tsum_norm ((q13 1).comp_injective Nat.succ_injective).norm).trans
        (Summable.tsum_le_tsum (fun k => hle_any (k + 1))
          ((q13 1).comp_injective Nat.succ_injective).norm hgeom1)
    have hshift : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1)) = 1 / 3 := by
      have q21 : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1)) = (1 / 4 : ℝ) * ∑' k : ℕ, (1 / 4 : ℝ) ^ k := by
        simp_rw [pow_succ']
        exact tsum_mul_left
      rw [q21, hgeom_val]
      norm_num
    rw [hshift, Real.norm_eq_abs] at hsum_norm
    linarith [(abs_le.mp hsum_norm).1]
  · rw [q6, (q13 1).tsum_eq_zero_add]
    have hs1 : Summable (fun k : ℕ => q0 (k + 1) 1) :=
      (q13 1).comp_injective Nat.succ_injective
    rw [hs1.tsum_eq_zero_add]
    have hg00 : q0 0 1 = 1 := by simp [q0]
    have hg01 : q0 1 1 = -(1 / 4 : ℝ) := by
      rw [q7]
      norm_num
    rw [hg00, hg01]
    have hs2 : Summable (fun k : ℕ => q0 (k + 2) 1) :=
      hs1.comp_injective Nat.succ_injective
    have hsum_norm : ‖∑' k : ℕ, q0 (k + 2) 1‖ ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 2) :=
      (norm_tsum_le_tsum_norm hs2.norm).trans
        (Summable.tsum_le_tsum (fun k => hle_any (k + 2)) hs2.norm hgeom2)
    have hshift2 : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 2)) = 1 / 12 := by
      have q21 : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 2)) =
          (1 / 16 : ℝ) * ∑' k : ℕ, (1 / 4 : ℝ) ^ k := by
        have hpow : ∀ k : ℕ, (1 / 4 : ℝ) ^ (k + 2) = (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k := by
          intro k
          rw [pow_add]
          ring
        simp_rw [hpow]
        exact tsum_mul_left
      rw [q21, hgeom_val]
      norm_num
    rw [hshift2, Real.norm_eq_abs] at hsum_norm
    linarith [(abs_le.mp hsum_norm).2]

private lemma q51 : q24 1 ≤ -(5 / 24 : ℝ) := by
  unfold q24
  rw [(q37 1).tsum_eq_zero_add]
  have hs1 : Summable (fun k : ℕ => q20 (k + 1) 1) :=
    (q37 1).comp_injective Nat.succ_injective
  rw [hs1.tsum_eq_zero_add]
  have hh00 : q20 0 1 = 0 := by simp [q20]
  have hh01 : q20 1 1 = -(1 / 4 : ℝ) := by
    rw [q27, q7]
    simp [harmonic_succ]
    norm_num
  rw [hh00, hh01]
  have hs2 : Summable (fun k : ℕ => q20 (k + 2) 1) :=
    hs1.comp_injective Nat.succ_injective
  have hgeom2 : Summable (fun k : ℕ => (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 2)) := by
    have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    exact ((summable_nat_add_iff 2).mpr h).mul_left (1 / 2)
  have hle : ∀ k : ℕ, ‖q20 (k + 2) 1‖ ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 2) := by
    intro k
    rw [q27, q7, one_pow, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (q28 (k + 2)), abs_div, abs_pow, abs_neg, abs_one, one_pow]
    have hden : (0 : ℝ) < (4 : ℝ) ^ (k + 2) * (Nat.factorial (k + 2) : ℝ) ^ 2 := by positivity
    rw [abs_of_pos hden, ← mul_div_assoc, mul_one]
    have hfac2 : (2 : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) := by
      have hnat : 2 ≤ Nat.factorial (k + 2) := by
        have q21 : k + 2 ≤ Nat.factorial (k + 2) := Nat.self_le_factorial (k + 2)
        omega
      exact_mod_cast hnat
    have hh : (harmonic (k + 2) : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) :=
      q30 (k + 2)
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (k + 2) := by positivity
    have hpow_eq : (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 2) = 1 / (2 * (4 : ℝ) ^ (k + 2)) := by
      rw [div_pow, one_pow]
      ring
    rw [hpow_eq, div_le_div_iff₀ hden (by positivity)]
    have hcoef : 2 * (harmonic (k + 2) : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) ^ 2 := by
      nlinarith [q28 (k + 2)]
    nlinarith
  have hsum_norm : ‖∑' k : ℕ, q20 (k + 2) 1‖ ≤ ∑' k : ℕ, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 2) :=
    (norm_tsum_le_tsum_norm hs2.norm).trans
      (Summable.tsum_le_tsum hle hs2.norm hgeom2)
  have hval : (∑' k : ℕ, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 2)) = 1 / 24 := by
    have hsum : (∑' k : ℕ, (1 / 4 : ℝ) ^ k) = (1 - 1 / 4 : ℝ)⁻¹ :=
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)
    have hpow : ∀ k : ℕ, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 2) =
        (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ k := by
      intro k
      rw [pow_add]
      ring
    simp_rw [hpow]
    rw [tsum_mul_left, hsum]
    norm_num
  rw [hval, Real.norm_eq_abs] at hsum_norm
  linarith [(abs_le.mp hsum_norm).2]

private lemma q52 : 0 < besselY0 1 := by
  rw [q43]
  have hcoef : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  refine mul_pos hcoef ?_
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hlog2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hgamma : (1 : ℝ) / 2 < Real.eulerMascheroniConstant :=
    Real.one_half_lt_eulerMascheroniConstant
  have hfactor : -(1 / 5 : ℝ) < Real.log (1 / 2 : ℝ) + Real.eulerMascheroniConstant := by
    linarith
  have ⟨hJlo, hJhi⟩ := q50
  have hS := q51
  have hprod : -(1 / 6 : ℝ) <
      (Real.log (1 / 2 : ℝ) + Real.eulerMascheroniConstant) * besselJ0 1 := by
    nlinarith
  linarith

/-!
## 2. Energy bounds for `u(x) = √x * Y_0(x)`
-/

private noncomputable def q53 (x : ℝ) : ℝ := Real.sqrt x * besselY0 x

private noncomputable def q54 (x : ℝ) : ℝ :=
  (2 * Real.sqrt x)⁻¹ * besselY0 x + Real.sqrt x * q44 x

private noncomputable def q55 (x : ℝ) : ℝ :=
  -(4 * x * Real.sqrt x)⁻¹ * besselY0 x + (Real.sqrt x)⁻¹ * q44 x +
    Real.sqrt x * q45 x

private lemma q56 {x : ℝ} (hx : 0 < x) :
    HasDerivAt q53 (q54 x) x := by
  have q21 : HasDerivAt Real.sqrt (2 * Real.sqrt x)⁻¹ x := by
    simpa [one_div] using Real.hasDerivAt_sqrt hx.ne'
  have q22 := q47 hx
  exact q21.mul q22

private lemma q57 {x : ℝ} (hx : 0 < x) :
    HasDerivAt q54 (q55 x) x := by
  have hs : HasDerivAt Real.sqrt (2 * Real.sqrt x)⁻¹ x := by
    simpa [one_div] using Real.hasDerivAt_sqrt hx.ne'
  have hs_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have h2s_ne : 2 * Real.sqrt x ≠ 0 := by positivity
  have hinv : HasDerivAt (fun y => (2 * Real.sqrt y)⁻¹) (-(4 * x * Real.sqrt x)⁻¹) x := by
    have h2s : HasDerivAt (fun y => 2 * Real.sqrt y) (2 * (2 * Real.sqrt x)⁻¹) x :=
      hs.const_mul 2
    refine (h2s.inv h2s_ne).congr_deriv ?_
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx)
    have hx_ne : x ≠ 0 := hx.ne'
    field_simp
    nlinarith [hsq]
  have hterm1 := hinv.mul (q47 hx)
  have hterm2 := hs.mul (q48 hx)
  refine (hterm1.add hterm2).congr_deriv ?_
  unfold q55
  field_simp
  ring

private lemma q58 {x : ℝ} (hx : 0 < x) :
    q55 x + q53 x = -q53 x / (4 * x ^ 2) := by
  unfold q53 q55
  have hode := q49 hx
  have hs_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hx_ne : x ≠ 0 := hx.ne'
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  field_simp
  rw [hsq]
  linear_combination 4 * x ^ 2 * hode

private noncomputable def q59 (x : ℝ) : ℝ := q53 x ^ 2 + q54 x ^ 2

private lemma q60 {x : ℝ} (hx : 0 < x) :
    HasDerivAt q59 (-(q53 x * q54 x) / (2 * x ^ 2)) x := by
  have q21 : HasDerivAt (fun y => q53 y ^ 2) (2 * q53 x ^ (2 - 1) * q54 x) x :=
    (q56 hx).pow 2
  have q22 : HasDerivAt (fun y => q54 y ^ 2) (2 * q54 x ^ (2 - 1) * q55 x) x :=
    (q57 hx).pow 2
  refine (q21.add q22).congr_deriv ?_
  have hode := q58 hx
  have hx_ne : x ≠ 0 := hx.ne'
  have hpow1 : (2 : ℕ) - 1 = 1 := rfl
  rw [hpow1, pow_one, pow_one]
  have hcomb : 2 * q53 x * q54 x + 2 * q54 x * q55 x =
      2 * q54 x * (q55 x + q53 x) := by ring
  rw [hcomb, hode]
  field_simp
  ring

private lemma q61 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => 1 / (4 * y)) (-(1 / (4 * x ^ 2))) x := by
  have h4x : HasDerivAt (fun y : ℝ => 4 * y) 4 x := by
    simpa using (hasDerivAt_id x).const_mul (4 : ℝ)
  have hinv := h4x.inv (by positivity : 4 * x ≠ 0)
  have hfun : (fun y : ℝ => 1 / (4 * y)) = (fun y : ℝ => (4 * y)⁻¹) := by
    ext y
    exact one_div (4 * y)
  rw [hfun]
  refine hinv.congr_deriv ?_
  have hx_ne : x ≠ 0 := hx.ne'
  field_simp

private lemma q62 :
    ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ ∀ x : ℝ, 1 ≤ x → c1 ≤ q59 x ∧ q59 x ≤ c2 := by
  have hE1_pos : 0 < q59 1 := by
    unfold q59 q53
    rw [Real.sqrt_one, one_mul]
    have hY1 : 0 < besselY0 1 := q52
    nlinarith [sq_nonneg (q54 1)]
  refine ⟨Real.exp (-(1 / 4 : ℝ)) * q59 1, Real.exp (1 / 4 : ℝ) * q59 1,
    by positivity, by positivity, ?_⟩
  have hF_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun y => Real.exp (1 / (4 * y)) * q59 y)
        (Real.exp (1 / (4 * x)) * -(1 / (4 * x ^ 2)) * q59 x +
          Real.exp (1 / (4 * x)) * (-(q53 x * q54 x) / (2 * x ^ 2))) x := by
    intro x hxpos
    exact (q61 hxpos).exp.mul (q60 hxpos)
  have hG_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun y => Real.exp (-(1 / (4 * y))) * q59 y)
        (Real.exp (-(1 / (4 * x))) * (1 / (4 * x ^ 2)) * q59 x +
          Real.exp (-(1 / (4 * x))) * (-(q53 x * q54 x) / (2 * x ^ 2))) x := by
    intro x hxpos
    have hneg : HasDerivAt (fun y : ℝ => -(1 / (4 * y))) (1 / (4 * x ^ 2)) x :=
      (q61 hxpos).neg.congr_deriv (neg_neg _)
    exact hneg.exp.mul (q60 hxpos)
  have hF_anti : AntitoneOn (fun x => Real.exp (1 / (4 * x)) * q59 x) (Set.Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
    · intro x hx
      exact (hF_deriv x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hF_deriv x (lt_trans zero_lt_one hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hxpos : 0 < x := lt_trans zero_lt_one hx
      rw [(hF_deriv x hxpos).deriv]
      have hexp : 0 < Real.exp (1 / (4 * x)) := Real.exp_pos _
      have hsq : 0 ≤ (q53 x + q54 x) ^ 2 := sq_nonneg _
      have hx2 : 0 < 4 * x ^ 2 := by positivity
      have hrewrite : Real.exp (1 / (4 * x)) * -(1 / (4 * x ^ 2)) * q59 x +
          Real.exp (1 / (4 * x)) * (-(q53 x * q54 x) / (2 * x ^ 2)) =
          -(Real.exp (1 / (4 * x)) * (q53 x + q54 x) ^ 2 / (4 * x ^ 2)) := by
        unfold q59
        field_simp
        ring
      rw [hrewrite]
      exact neg_nonpos.mpr (by positivity)
  have hG_mono : MonotoneOn (fun x => Real.exp (-(1 / (4 * x))) * q59 x) (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro x hx
      exact (hG_deriv x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hG_deriv x (lt_trans zero_lt_one hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hxpos : 0 < x := lt_trans zero_lt_one hx
      rw [(hG_deriv x hxpos).deriv]
      have hexp : 0 < Real.exp (-(1 / (4 * x))) := Real.exp_pos _
      have hsq : 0 ≤ (q53 x - q54 x) ^ 2 := sq_nonneg _
      have hx2 : 0 < 4 * x ^ 2 := by positivity
      have hrewrite : Real.exp (-(1 / (4 * x))) * (1 / (4 * x ^ 2)) * q59 x +
          Real.exp (-(1 / (4 * x))) * (-(q53 x * q54 x) / (2 * x ^ 2)) =
          Real.exp (-(1 / (4 * x))) * (q53 x - q54 x) ^ 2 / (4 * x ^ 2) := by
        unfold q59
        field_simp
        ring
      rw [hrewrite]
      positivity
  intro x hx
  have hEx_nonneg : 0 ≤ q59 x := by
    unfold q59
    positivity
  have hupper : q59 x ≤ Real.exp (1 / 4 : ℝ) * q59 1 := by
    have q21 : Real.exp (1 / (4 * x)) * q59 x ≤ Real.exp (1 / (4 * 1)) * q59 1 :=
      hF_anti (Set.self_mem_Ici) hx hx
    have hge1 : 1 ≤ Real.exp (1 / (4 * x)) := Real.one_le_exp (by positivity)
    have q22 : q59 x ≤ Real.exp (1 / (4 * x)) * q59 x :=
      le_mul_of_one_le_left hEx_nonneg hge1
    simpa [mul_one] using q22.trans q21
  have hlower : Real.exp (-(1 / 4 : ℝ)) * q59 1 ≤ q59 x := by
    have q21 : Real.exp (-(1 / (4 * 1))) * q59 1 ≤ Real.exp (-(1 / (4 * x))) * q59 x :=
      hG_mono (Set.self_mem_Ici) hx hx
    have hle1 : Real.exp (-(1 / (4 * x))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have q22 : Real.exp (-(1 / (4 * x))) * q59 x ≤ q59 x :=
      mul_le_of_le_one_left hEx_nonneg hle1
    simpa [mul_one] using q21.trans q22
  exact ⟨hlower, hupper⟩

/-!
## 3. Complexified phase convergence and asymptotic formula for `besselY0`
-/

private noncomputable def q63 (x : ℝ) : ℂ :=
  Complex.exp (-(x : ℂ) * Complex.I) * ((q54 x : ℂ) + (q53 x : ℂ) * Complex.I)

private noncomputable def q64 (x : ℝ) : ℂ :=
  Complex.exp (-(x : ℂ) * Complex.I) * (-(q53 x : ℂ) / (4 * (x : ℂ) ^ 2))

private lemma q65 {x : ℝ} (hx : 0 < x) : HasDerivAt q63 (q64 x) x := by
  have h_ofReal : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) x :=
    Complex.ofRealCLM.hasDerivAt
  have hexp_arg : HasDerivAt (fun y : ℝ => -(y : ℂ) * Complex.I) (-Complex.I) x := by
    have q21 := h_ofReal.neg.mul_const Complex.I
    simpa using q21
  have hexp : HasDerivAt (fun y : ℝ => Complex.exp (-(y : ℂ) * Complex.I))
      (Complex.exp (-(x : ℂ) * Complex.I) * (-Complex.I)) x :=
    hexp_arg.cexp
  have hu : HasDerivAt (fun y : ℝ => (q53 y : ℂ)) (q54 x : ℂ) x :=
    (q56 hx).ofReal_comp
  have hu' : HasDerivAt (fun y : ℝ => (q54 y : ℂ)) (q55 x : ℂ) x :=
    (q57 hx).ofReal_comp
  have hcomb : HasDerivAt (fun y : ℝ => (q54 y : ℂ) + (q53 y : ℂ) * Complex.I)
      ((q55 x : ℂ) + (q54 x : ℂ) * Complex.I) x :=
    hu'.add (hu.mul_const Complex.I)
  refine (hexp.mul hcomb).congr_deriv ?_
  unfold q64
  have hode : (q55 x : ℂ) + (q53 x : ℂ) = -(q53 x : ℂ) / (4 * (x : ℂ) ^ 2) := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) (q58 hx)
    simpa using h
  calc
    Complex.exp (-(x : ℂ) * Complex.I) * -Complex.I *
          ((q54 x : ℂ) + (q53 x : ℂ) * Complex.I) +
        Complex.exp (-(x : ℂ) * Complex.I) * ((q55 x : ℂ) + (q54 x : ℂ) * Complex.I)
      = Complex.exp (-(x : ℂ) * Complex.I) * ((q55 x : ℂ) + (q53 x : ℂ)) := by
        ring_nf
        rw [Complex.I_sq]
        ring
    _ = Complex.exp (-(x : ℂ) * Complex.I) * (-(q53 x : ℂ) / (4 * (x : ℂ) ^ 2)) := by
        rw [hode]

private lemma q66 (x : ℝ) : ‖q63 x‖ = Real.sqrt (q59 x) := by
  unfold q63 q59
  rw [norm_mul]
  have q21 : ‖Complex.exp (-(x : ℂ) * Complex.I)‖ = 1 := by
    have : -(x : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [q21, one_mul, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, zero_add]
  ring_nf

private lemma q67 :
    ∃ R φ M : ℝ, 0 < R ∧ 0 ≤ M ∧
      ∀ x : ℝ, 1 ≤ x → |Real.sqrt x * besselY0 x - R * Real.sin (x + φ)| ≤ M / x := by
  obtain ⟨c1, c2, hc1, hc2, hE⟩ := q62
  set M : ℝ := Real.sqrt c2 / 4
  have hM_nonneg : 0 ≤ M := by positivity
  have hnorm_deriv : ∀ t : ℝ, 1 ≤ t → ‖q64 t‖ ≤ M / t ^ 2 := by
    intro t ht
    unfold q64
    rw [norm_mul]
    have q21 : ‖Complex.exp (-(t : ℂ) * Complex.I)‖ = 1 := by
      have : -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [q21, one_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4, abs_of_pos htpos]
    have hu_le : |q53 t| ≤ Real.sqrt c2 := by
      have hsq : q53 t ^ 2 ≤ c2 := by
        have hEt := (hE t ht).2
        unfold q59 at hEt
        nlinarith [sq_nonneg (q54 t)]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    calc |q53 t| / (4 * t ^ 2)
        ≤ Real.sqrt c2 / (4 * t ^ 2) := div_le_div_of_nonneg_right hu_le (by positivity)
      _ = M / t ^ 2 := by simp [M, div_div]
  have hz_diff : ∀ x y : ℝ, 1 ≤ x → x ≤ y → ‖q63 y - q63 x‖ ≤ M / x := by
    intro x y hx hxy
    have hcont_u : ContinuousOn q53 (Set.uIcc x y) := by
      intro t ht
      rw [Set.uIcc_of_le hxy] at ht
      have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (hx.trans ht.1)
      exact (q56 htpos).continuousAt.continuousWithinAt
    have hcont_z' : ContinuousOn q64 (Set.uIcc x y) := by
      unfold q64
      have q21 : ContinuousOn (fun t : ℝ => Complex.exp (-(t : ℂ) * Complex.I)) (Set.uIcc x y) :=
        ((Complex.continuous_ofReal.neg.mul continuous_const).cexp).continuousOn
      have q22 : ContinuousOn (fun t : ℝ => -(q53 t : ℂ)) (Set.uIcc x y) :=
        (Complex.continuous_ofReal.comp_continuousOn hcont_u).neg
      have h3 : ContinuousOn (fun t : ℝ => 4 * (t : ℂ) ^ 2) (Set.uIcc x y) :=
        (continuous_const.mul (Complex.continuous_ofReal.pow 2)).continuousOn
      have hne : ∀ t ∈ Set.uIcc x y, 4 * (t : ℂ) ^ 2 ≠ 0 := by
        intro t ht
        rw [Set.uIcc_of_le hxy] at ht
        have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (hx.trans ht.1)
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr htpos.ne'))
      exact q21.mul (q22.div h3 hne)
    have hint_z' : IntervalIntegrable q64 MeasureTheory.volume x y :=
      hcont_z'.intervalIntegrable
    have hftc : ∫ t in x..y, q64 t = q63 y - q63 x := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht
        rw [Set.uIcc_of_le hxy] at ht
        exact q65 (lt_of_lt_of_le zero_lt_one (hx.trans ht.1))
      · exact hint_z'
    have hcont_rhs : ContinuousOn (fun t : ℝ => M / t ^ 2) (Set.uIcc x y) := by
      refine continuousOn_const.div (continuous_pow 2).continuousOn ?_
      intro t ht
      rw [Set.uIcc_of_le hxy] at ht
      exact pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one (hx.trans ht.1)).ne'
    have hint_rhs : IntervalIntegrable (fun t : ℝ => M / t ^ 2) MeasureTheory.volume x y :=
      hcont_rhs.intervalIntegrable
    have hftc_rhs : ∫ t in x..y, (M / t ^ 2) = (-M / y) - (-M / x) := by
      have hfun_eq : (fun s : ℝ => -M / s) = (fun s : ℝ => (-M) * s⁻¹) := by
        ext s
        exact div_eq_mul_inv (-M) s
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => -M / s)
      · intro t ht
        rw [Set.uIcc_of_le hxy] at ht
        have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (hx.trans ht.1)
        rw [hfun_eq]
        refine ((hasDerivAt_inv htpos.ne').const_mul (-M)).congr_deriv ?_
        ring_nf
      · exact hint_rhs
    have hnorm_le : ‖∫ t in x..y, q64 t‖ ≤ ∫ t in x..y, ‖q64 t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hxy
    have hmono : ∫ t in x..y, ‖q64 t‖ ≤ ∫ t in x..y, (M / t ^ 2) :=
      intervalIntegral.integral_mono_on hxy hint_z'.norm hint_rhs
        (fun t ht => hnorm_deriv t (hx.trans ht.1))
    rw [← hftc]
    have hypos : 0 < y := lt_of_lt_of_le zero_lt_one (hx.trans hxy)
    have hfinal : (-M / y) - (-M / x) ≤ M / x := by
      have : 0 ≤ M / y := by positivity
      linarith [neg_div y M, neg_div x M]
    exact hnorm_le.trans (hmono.trans (hftc_rhs ▸ hfinal))
  have hcauchy : CauchySeq (fun n : ℕ => q63 ((n : ℝ) + 1)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h1m : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hM_lt : ∀ k : ℕ, N ≤ k → M / ((k : ℝ) + 1) < ε := by
      intro k hk
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hkpos]
      have hNk : (N : ℝ) < (k : ℝ) + 1 := by
        have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hM_lt_N : M < ε * (N : ℝ) := by
        rw [mul_comm]
        exact (div_lt_iff₀ hε).mp hN
      nlinarith
    rcases le_total m n with hmn | hnm
    · rw [norm_sub_rev]
      exact (hz_diff ((m : ℝ) + 1) ((n : ℝ) + 1) h1m
        (by exact_mod_cast Nat.add_le_add_right hmn 1)).trans_lt (hM_lt m hm)
    · exact (hz_diff ((n : ℝ) + 1) ((m : ℝ) + 1) h1n
        (by exact_mod_cast Nat.add_le_add_right hnm 1)).trans_lt (hM_lt n hn)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hL_norm_ge : Real.sqrt c1 ≤ ‖L‖ := by
    have hnorm_tend : Filter.Tendsto (fun n : ℕ => ‖q63 ((n : ℝ) + 1)‖) Filter.atTop (nhds ‖L‖) :=
      hL.norm
    exact ge_of_tendsto hnorm_tend (Filter.Eventually.of_forall fun n => by
      rw [q66]
      exact Real.sqrt_le_sqrt (hE ((n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])).1)
  have hR_pos : 0 < ‖L‖ := lt_of_lt_of_le (Real.sqrt_pos.mpr hc1) hL_norm_ge
  have hdist_L : ∀ x : ℝ, 1 ≤ x → ‖q63 x - L‖ ≤ M / x := by
    intro x hx
    have htend : Filter.Tendsto (fun n : ℕ => ‖q63 ((n : ℝ) + 1) - q63 x‖)
        Filter.atTop (nhds ‖L - q63 x‖) :=
      (hL.sub tendsto_const_nhds).norm
    have hev : ∀ᶠ n : ℕ in Filter.atTop, ‖q63 ((n : ℝ) + 1) - q63 x‖ ≤ M / x := by
      obtain ⟨N, hN⟩ := exists_nat_ge x
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have hxn : x ≤ (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact hz_diff x ((n : ℝ) + 1) hx hxn
    rw [norm_sub_rev]
    exact le_of_tendsto htend hev
  refine ⟨‖L‖, Complex.arg L, M, hR_pos, hM_nonneg, ?_⟩
  intro x hx
  have hmul : Complex.exp ((x : ℂ) * Complex.I) * (q63 x - L) =
      ((q54 x : ℂ) + (q53 x : ℂ) * Complex.I) -
        (‖L‖ : ℂ) * Complex.exp (((x + Complex.arg L : ℝ) : ℂ) * Complex.I) := by
    unfold q63
    rw [mul_sub, ← mul_assoc, ← Complex.exp_add]
    have q20 : (x : ℂ) * Complex.I + -(x : ℂ) * Complex.I = 0 := by ring
    rw [q20, Complex.exp_zero, one_mul]
    congr 1
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I L]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have him : (Complex.exp ((x : ℂ) * Complex.I) * (q63 x - L)).im =
      Real.sqrt x * besselY0 x - ‖L‖ * Real.sin (x + Complex.arg L) := by
    rw [hmul]
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, zero_mul, add_zero,
      zero_add, Complex.exp_ofReal_mul_I_im, q53]
  have hnorm_eq : ‖Complex.exp ((x : ℂ) * Complex.I) * (q63 x - L)‖ = ‖q63 x - L‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc |Real.sqrt x * besselY0 x - ‖L‖ * Real.sin (x + Complex.arg L)|
      = |(Complex.exp ((x : ℂ) * Complex.I) * (q63 x - L)).im| := by rw [him]
    _ ≤ ‖Complex.exp ((x : ℂ) * Complex.I) * (q63 x - L)‖ := Complex.abs_im_le_norm _
    _ = ‖q63 x - L‖ := hnorm_eq
    _ ≤ M / x := hdist_L x hx

/-!
## 4. Elementary pigeonhole density of `θ₀ + k * d (mod 2π)` via `irrational_pi`
-/

private lemma q68 (d : ℕ) (hd : 0 < d) (θ₀ : ℝ) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ (1 : ℝ) / 2 < Real.sin (θ₀ + (k : ℝ) * (d : ℝ)) := by
  set α : ℝ := (d : ℝ) / (2 * Real.pi)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hα_irr : Irrational α := by
    intro ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by
      intro q20
      rw [q20, Rat.cast_zero] at hq
      have hα_pos : 0 < α := by positivity
      linarith
    have hpi_rat : (((d : ℚ) / (2 * q) : ℚ) : ℝ) = Real.pi := by
      have hq' : (q : ℝ) * (2 * Real.pi) = (d : ℝ) := by
        have := (div_eq_iff (by positivity : (2 * Real.pi) ≠ 0)).mp hq.symm
        exact this.symm
      push_cast
      have hqr : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq_ne
      field_simp
      linarith
    exact irrational_pi ⟨(d : ℚ) / (2 * q), hpi_rat⟩
  let bucket : Fin 11 → Fin 10 := fun i =>
    ⟨Nat.floor (10 * Int.fract ((i.val : ℝ) * α)), by
      have hf := Int.fract_lt_one ((i.val : ℝ) * α)
      have h10 : 10 * Int.fract ((i.val : ℝ) * α) < 10 := by linarith
      exact Nat.floor_lt (by have := Int.fract_nonneg ((i.val : ℝ) * α); linarith) |>.mpr h10⟩
  have hcard : Fintype.card (Fin 10) < Fintype.card (Fin 11) := by simp
  obtain ⟨i, j, hij, hbuck⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hstep : ∃ s : ℕ, 0 < s ∧ ∃ m : ℤ, 0 < |(s : ℝ) * α - (m : ℝ)| ∧
      |(s : ℝ) * α - (m : ℝ)| < 1 / 10 := by
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij.symm hbuck.symm (by omega)
    set s : ℕ := j.val - i.val
    have hs : 0 < s := by omega
    set m : ℤ := ⌊(j.val : ℝ) * α⌋ - ⌊(i.val : ℝ) * α⌋
    refine ⟨s, hs, m, ?_, ?_⟩
    · rw [abs_pos]
      intro hzero
      have heq : (s : ℝ) * α = (m : ℝ) := sub_eq_zero.mp hzero
      have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
      apply hα_irr
      refine ⟨(m : ℚ) / (s : ℚ), ?_⟩
      push_cast
      exact (div_eq_iff hs_ne).mpr (by linarith)
    · have hb : Nat.floor (10 * Int.fract ((i.val : ℝ) * α)) =
          Nat.floor (10 * Int.fract ((j.val : ℝ) * α)) :=
        congrArg Fin.val hbuck
      have hi_nonneg : 0 ≤ 10 * Int.fract ((i.val : ℝ) * α) := by
        have := Int.fract_nonneg ((i.val : ℝ) * α); linarith
      have hj_nonneg : 0 ≤ 10 * Int.fract ((j.val : ℝ) * α) := by
        have := Int.fract_nonneg ((j.val : ℝ) * α); linarith
      have hi1 := Nat.floor_le hi_nonneg
      have hi2 := Nat.lt_floor_add_one (10 * Int.fract ((i.val : ℝ) * α))
      have hj1 := Nat.floor_le hj_nonneg
      have hj2 := Nat.lt_floor_add_one (10 * Int.fract ((j.val : ℝ) * α))
      rw [hb] at hi1 hi2
      have hdiff : (s : ℝ) * α - (m : ℝ) =
          Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α) := by
        have hs_cast : (s : ℝ) = (j.val : ℝ) - (i.val : ℝ) := by
          exact Nat.cast_sub (le_of_lt hlt)
        simp only [m, Int.cast_sub, Int.fract, hs_cast]
        ring
      rw [hdiff, abs_lt]
      constructor <;> linarith
  obtain ⟨s, hs, m, hδ_pos, hδ_lt⟩ := hstep
  set δ : ℝ := (s : ℝ) * α - (m : ℝ)
  set y0 : ℝ := (θ₀ + (N : ℝ) * (d : ℝ)) / (2 * Real.pi)
  have hhit : ∃ t : ℕ, ∃ n : ℤ,
      (n : ℝ) + 1 / 8 < y0 + (t : ℝ) * δ ∧ y0 + (t : ℝ) * δ < (n : ℝ) + 1 / 4 := by
    have hδ_ne : δ ≠ 0 := abs_pos.mp hδ_pos
    rcases lt_or_gt_of_ne hδ_ne with hδ_neg | hδ_p
    · have hnd_pos : 0 < -δ := neg_pos.mpr hδ_neg
      have hnd_lt : -δ < 1 / 10 := by
        rw [abs_of_neg hδ_neg] at hδ_lt
        exact hδ_lt
      set n : ℤ := ⌊y0⌋ - 1
      have htarget : (n : ℝ) + 1 / 4 < y0 := by
        have := Int.floor_le y0
        simp only [n, Int.cast_sub, Int.cast_one]
        linarith
      set qval : ℝ := (y0 - ((n : ℝ) + 1 / 4)) / (-δ)
      have hqval_nonneg : 0 ≤ qval := div_nonneg (by linarith) (le_of_lt hnd_pos)
      set t : ℕ := Nat.floor qval + 1
      have ht_lo : qval < (t : ℝ) := by
        push_cast [t]
        exact Nat.lt_floor_add_one qval
      have ht_hi : (t : ℝ) - 1 ≤ qval := by
        push_cast [t]
        linarith [Nat.floor_le hqval_nonneg]
      refine ⟨t, n, ?_, ?_⟩
      · have q21 : ((t : ℝ) - 1) * (-δ) ≤ y0 - ((n : ℝ) + 1 / 4) :=
          (le_div_iff₀ hnd_pos).mp ht_hi
        linarith
      · have q21 : y0 - ((n : ℝ) + 1 / 4) < (t : ℝ) * (-δ) :=
          (div_lt_iff₀ hnd_pos).mp ht_lo
        linarith
    · have hδ_lt' : δ < 1 / 10 := by
        rw [abs_of_pos hδ_p] at hδ_lt
        exact hδ_lt
      set n : ℤ := ⌈y0⌉
      have htarget : y0 < (n : ℝ) + 1 / 8 := by
        have := Int.le_ceil y0
        linarith
      set qval : ℝ := (((n : ℝ) + 1 / 8) - y0) / δ
      have hqval_nonneg : 0 ≤ qval := div_nonneg (by linarith) (le_of_lt hδ_p)
      set t : ℕ := Nat.floor qval + 1
      have ht_lo : qval < (t : ℝ) := by
        push_cast [t]
        exact Nat.lt_floor_add_one qval
      have ht_hi : (t : ℝ) - 1 ≤ qval := by
        push_cast [t]
        linarith [Nat.floor_le hqval_nonneg]
      refine ⟨t, n, ?_, ?_⟩
      · have q21 : ((n : ℝ) + 1 / 8) - y0 < (t : ℝ) * δ :=
          (div_lt_iff₀ hδ_p).mp ht_lo
        linarith
      · have q21 : ((t : ℝ) - 1) * δ ≤ ((n : ℝ) + 1 / 8) - y0 :=
          (le_div_iff₀ hδ_p).mp ht_hi
        linarith
  obtain ⟨t, n, hlo, hhi⟩ := hhit
  set k : ℕ := N + t * s
  refine ⟨k, Nat.le_add_right N (t * s), ?_⟩
  set r : ℤ := n + (t : ℤ) * m
  set ψ : ℝ := θ₀ + (k : ℝ) * (d : ℝ) - (r : ℝ) * (2 * Real.pi)
  have hψ_eq : ψ = (y0 + (t : ℝ) * δ - (n : ℝ)) * (2 * Real.pi) := by
    simp only [ψ, k, r, y0, δ, α]
    push_cast
    have h2pi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp
    ring
  have hψ_lo : Real.pi / 4 < ψ := by
    rw [hψ_eq]
    nlinarith [hlo, hpi_pos]
  have hψ_hi : ψ < Real.pi / 2 := by
    rw [hψ_eq]
    nlinarith [hhi, hpi_pos]
  have hsin_eq : Real.sin (θ₀ + (k : ℝ) * (d : ℝ)) = Real.sin ψ := by
    have harg : θ₀ + (k : ℝ) * (d : ℝ) = ψ + (r : ℝ) * (2 * Real.pi) := by
      simp [ψ]
    rw [harg, Real.sin_add_int_mul_two_pi]
  rw [hsin_eq]
  have hmono : Real.sin (Real.pi / 4) < Real.sin ψ := by
    apply Real.strictMonoOn_sin
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, le_of_lt hψ_hi⟩
    · exact hψ_lo
  have hsin_pi4 : (1 : ℝ) / 2 < Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  exact hsin_pi4.trans hmono

private lemma q69 (d : ℕ) (hd : 0 < d) (θ₀ : ℝ) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ Real.sin (θ₀ + (k : ℝ) * (d : ℝ)) < -((1 : ℝ) / 2) := by
  obtain ⟨k, hk, hsin⟩ := q68 d hd (θ₀ + Real.pi) N
  refine ⟨k, hk, ?_⟩
  have heq : θ₀ + Real.pi + (k : ℝ) * (d : ℝ) = θ₀ + (k : ℝ) * (d : ℝ) + Real.pi := by ring
  rw [heq, Real.sin_add_pi] at hsin
  linarith

/-!
## 5. Well-definedness of `a046961` and disproof of the linear recurrence
-/

private lemma q70 (a : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, a < m ∧ 0 < besselY0 m ∧ besselY0 m < ε := by
  obtain ⟨R, φ, M, hR, hM, hasymp⟩ := q67
  obtain ⟨N1, hN1⟩ := exists_nat_gt (4 * M / R)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (((R + M) / ε) ^ 2)
  set N : ℕ := max (max (a + 1) 1) (max N1 N2)
  obtain ⟨m, hmN, hsin⟩ := q68 1 Nat.one_pos φ N
  have hm_a : a < m := by omega
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hmpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm1
  have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
  have hsin' : (1 : ℝ) / 2 < Real.sin ((m : ℝ) + φ) := by
    simpa [add_comm, mul_one] using hsin
  have hM_m : M / (m : ℝ) < R / 4 := by
    have hN1_le : (N1 : ℝ) ≤ (m : ℝ) := by
      have : N1 ≤ m := by omega
      exact_mod_cast this
    have hlt : 4 * M / R < (m : ℝ) := lt_of_lt_of_le hN1 hN1_le
    rw [div_lt_iff₀ hR] at hlt
    rw [div_lt_iff₀ hmpos]
    linarith
  have habs := hasymp (m : ℝ) hm1
  have hlo : R * Real.sin ((m : ℝ) + φ) - M / (m : ℝ) ≤ Real.sqrt (m : ℝ) * besselY0 m := by
    linarith [(abs_le.mp habs).1]
  have hhi : Real.sqrt (m : ℝ) * besselY0 m ≤ R * Real.sin ((m : ℝ) + φ) + M / (m : ℝ) := by
    linarith [(abs_le.mp habs).2]
  have hY_pos : 0 < besselY0 m := by
    have hprod_pos : 0 < Real.sqrt (m : ℝ) * besselY0 m := by nlinarith
    exact pos_of_mul_pos_right hprod_pos (le_of_lt hsqrtm_pos)
  have hY_lt : besselY0 m < ε := by
    have hsin_le : Real.sin ((m : ℝ) + φ) ≤ 1 := Real.sin_le_one _
    have hM_le : M / (m : ℝ) ≤ M := div_le_self hM hm1
    have hprod_le : Real.sqrt (m : ℝ) * besselY0 m ≤ R + M := by nlinarith
    have hN2_le : (N2 : ℝ) ≤ (m : ℝ) := by
      have : N2 ≤ m := by omega
      exact_mod_cast this
    have hsq_lt : ((R + M) / ε) ^ 2 < (m : ℝ) := lt_of_lt_of_le hN2 hN2_le
    have hsqrt_gt : (R + M) / ε < Real.sqrt (m : ℝ) := by
      rw [Real.lt_sqrt (by positivity)]
      exact hsq_lt
    have hRM_lt : R + M < ε * Real.sqrt (m : ℝ) := by
      rw [mul_comm]
      exact (div_lt_iff₀ hε).mp hsqrt_gt
    have hlt' : Real.sqrt (m : ℝ) * besselY0 m < Real.sqrt (m : ℝ) * ε := by linarith
    exact lt_of_mul_lt_mul_left hlt' (le_of_lt hsqrtm_pos)
  exact ⟨m, hm_a, hY_pos, hY_lt⟩

private lemma q71 (n : ℕ) :
    0 < besselY0 (a046961 n) ∧ a046961 n < a046961 (n + 1) := by
  have hpos : ∀ k : ℕ, 0 < besselY0 (a046961 k) := by
    intro k
    induction k with
    | zero =>
      simp only [a046961, Nat.cast_one]
      exact q52
    | succ k ih =>
      have hne : {m : ℕ | a046961 k < m ∧ 0 < besselY0 m ∧ besselY0 m < besselY0 (a046961 k)}.Nonempty :=
        q70 (a046961 k) (besselY0 (a046961 k)) ih
      have hmem := Nat.sInf_mem hne
      simpa [a046961] using hmem.2.1
  have hpos_n := hpos n
  have hne : {m : ℕ | a046961 n < m ∧ 0 < besselY0 m ∧ besselY0 m < besselY0 (a046961 n)}.Nonempty :=
    q70 (a046961 n) (besselY0 (a046961 n)) hpos_n
  have hmem := Nat.sInf_mem hne
  exact ⟨hpos_n, by simpa [a046961] using hmem.1⟩

private lemma q72 :
    ¬ (∀ n > 9, a046961 n + a046961 (n - 2) = 2 * a046961 (n - 1)) := by
  intro hmain
  set a8 : ℕ := a046961 8
  set a9 : ℕ := a046961 9
  have ha8_lt : a8 < a9 := (q71 8).2
  set d : ℕ := a9 - a8
  have hd_pos : 0 < d := by omega
  have hlin : ∀ k : ℕ, a046961 (8 + k) = a8 + k * d := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k with
      | 0 => simp [a8]
      | 1 =>
        change a9 = a8 + 1 * d
        omega
      | j + 2 =>
        have hrec := hmain (8 + (j + 2)) (by omega)
        have q21 : 8 + (j + 2) - 2 = 8 + j := by omega
        have q22 : 8 + (j + 2) - 1 = 8 + (j + 1) := by omega
        rw [q21, q22] at hrec
        have ih0 := ih j (by omega)
        have ih1 := ih (j + 1) (by omega)
        rw [ih0, ih1] at hrec
        have : (j + 2) * d = j * d + 2 * d := by ring
        have : (j + 1) * d = j * d + d := by ring
        omega
  obtain ⟨R, φ, M, hR, hM, hasymp⟩ := q67
  obtain ⟨N1, hN1⟩ := exists_nat_gt (4 * M / R)
  set N : ℕ := max N1 1
  obtain ⟨k, hkN, hsin⟩ := q69 d hd_pos ((a8 : ℝ) + φ) N
  set m : ℕ := a046961 (8 + k)
  have hm_eq : m = a8 + k * d := hlin k
  have hk_le_m : k ≤ m := by
    have hkd : k ≤ k * d := Nat.le_mul_of_pos_right k hd_pos
    omega
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hmpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm1
  have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
  have hM_m : M / (m : ℝ) < R / 4 := by
    have hN1_le : (N1 : ℝ) ≤ (m : ℝ) := by
      have : N1 ≤ m := by omega
      exact_mod_cast this
    have hlt : 4 * M / R < (m : ℝ) := lt_of_lt_of_le hN1 hN1_le
    rw [div_lt_iff₀ hR] at hlt
    rw [div_lt_iff₀ hmpos]
    linarith
  have hsin' : Real.sin ((m : ℝ) + φ) < -((1 : ℝ) / 2) := by
    have harg : (m : ℝ) + φ = (a8 : ℝ) + φ + (k : ℝ) * (d : ℝ) := by
      rw [hm_eq]
      push_cast
      ring
    rw [harg]
    exact hsin
  have habs := hasymp (m : ℝ) hm1
  have hhi : Real.sqrt (m : ℝ) * besselY0 m ≤ R * Real.sin ((m : ℝ) + φ) + M / (m : ℝ) := by
    linarith [(abs_le.mp habs).2]
  have hprod_neg : Real.sqrt (m : ℝ) * besselY0 m < 0 := by nlinarith
  have hY_pos : 0 < besselY0 m := (q71 (8 + k)).1
  have hprod_pos : 0 < Real.sqrt (m : ℝ) * besselY0 m := mul_pos hsqrtm_pos hY_pos
  linarith

end OMA.OEIS_A046961

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a046961.main) :=
  OMA.OEIS_A046961.q72
