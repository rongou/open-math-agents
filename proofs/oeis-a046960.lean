import OMAStatements.S_oeis_a046960
import Mathlib

namespace OMA.OEIS_A046960

open OMA.S_oeis_a046960
open Real Set MeasureTheory Filter

private abbrev ci : ℂ := Complex.I
private abbrev fac : ℕ → ℕ := Nat.factorial
private noncomputable abbrev qexp : ℂ → ℂ := Complex.exp
private lemma fac_succ (n : ℕ) : fac (n + 1) = (n + 1) * fac n := Nat.factorial_succ n

/-!
## 1. Termwise differentiation of `besselJ0` and Bessel's ODE
-/

private noncomputable def g0 (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * (x / 2) ^ (2 * k) / ((fac k : ℝ) ^ 2)

private noncomputable def g1 (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * x ^ (2 * k + 1) /
    (2 * (4 : ℝ) ^ k * (fac k : ℝ) * (fac (k + 1) : ℝ))

private noncomputable def g2 (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * (2 * (k : ℝ) + 1) * x ^ (2 * k) /
    (2 * (4 : ℝ) ^ k * (fac k : ℝ) * (fac (k + 1) : ℝ))

private noncomputable def g0' (k : ℕ) (x : ℝ) : ℝ :=
  match k with
  | 0 => 0
  | m + 1 => g1 m x

private noncomputable def besselJ0' (x : ℝ) : ℝ := ∑' k : ℕ, g1 k x

private noncomputable def besselJ0'' (x : ℝ) : ℝ := ∑' k : ℕ, g2 k x

private lemma besselJ0_eq_tsum (x : ℝ) : besselJ0 x = ∑' k : ℕ, g0 k x := rfl

private lemma g0_eq (k : ℕ) (x : ℝ) :
    g0 k x = (-1 : ℝ) ^ k * x ^ (2 * k) / ((4 : ℝ) ^ k * (fac k : ℝ) ^ 2) := by
  unfold g0
  have h4 : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by
    rw [pow_mul]
    norm_num
  rw [div_pow, h4]
  ring

private lemma hasDerivAt_g0 (k : ℕ) (x : ℝ) : HasDerivAt (g0 k) (g0' k x) x := by
  cases k with
  | zero =>
    have hconst : g0 0 = fun _ => (1 : ℝ) := by
      ext y
      simp [g0]
    rw [hconst]
    simpa [g0'] using hasDerivAt_const x (1 : ℝ)
  | succ m =>
    have hfun : g0 (m + 1) = fun y =>
        ((-1 : ℝ) ^ (m + 1) / ((4 : ℝ) ^ (m + 1) * (fac (m + 1) : ℝ) ^ 2)) *
          y ^ (2 * (m + 1)) := by
      ext y
      rw [g0_eq]
      ring
    rw [hfun]
    have hpow : HasDerivAt (fun y : ℝ => y ^ (2 * (m + 1)))
        (((2 * (m + 1) : ℕ) : ℝ) * x ^ (2 * (m + 1) - 1)) x := hasDerivAt_pow (2 * (m + 1)) x
    have hmul := hpow.const_mul
      ((-1 : ℝ) ^ (m + 1) / ((4 : ℝ) ^ (m + 1) * (fac (m + 1) : ℝ) ^ 2))
    refine hmul.congr_deriv ?_
    simp only [g0', g1]
    have hfac : (fac (m + 1) : ℝ) = ((m : ℝ) + 1) * (fac m : ℝ) := by
      rw [fac_succ]
      push_cast
      ring
    have hm1 : (fac (m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm : (fac m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
    have hexp : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hexp, pow_succ]
    push_cast
    rw [hfac] at hm1 ⊢
    field_simp
    ring

private lemma hasDerivAt_g1 (k : ℕ) (x : ℝ) : HasDerivAt (g1 k) (g2 k x) x := by
  have hfun : g1 k = fun y =>
      ((-1 : ℝ) ^ (k + 1) /
        (2 * (4 : ℝ) ^ k * (fac k : ℝ) * (fac (k + 1) : ℝ))) *
        y ^ (2 * k + 1) := by
    ext y
    unfold g1
    ring
  rw [hfun]
  have hpow : HasDerivAt (fun y : ℝ => y ^ (2 * k + 1))
      (((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k + 1 - 1)) x := hasDerivAt_pow (2 * k + 1) x
  have hmul := hpow.const_mul
    ((-1 : ℝ) ^ (k + 1) /
      (2 * (4 : ℝ) ^ k * (fac k : ℝ) * (fac (k + 1) : ℝ)))
  refine hmul.congr_deriv ?_
  unfold g2
  have hexp : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hexp]
  push_cast
  ring

private lemma norm_g0_le (k : ℕ) (x : ℝ) :
    ‖g0 k x‖ ≤ (x ^ 2) ^ k / (fac k : ℝ) := by
  rw [g0_eq, norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_pow]
  have hfacpos : (0 : ℝ) < (fac k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hden : (0 : ℝ) < (4 : ℝ) ^ k * (fac k : ℝ) ^ 2 := by positivity
  rw [abs_of_pos hden]
  have hpow : |x| ^ (2 * k) = (x ^ 2) ^ k := by
    rw [pow_mul, sq_abs]
  rw [hpow]
  have hfac1 : (1 : ℝ) ≤ (fac k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hden_ge : (fac k : ℝ) ≤ (4 : ℝ) ^ k * (fac k : ℝ) ^ 2 := by
    have h1 : (fac k : ℝ) ≤ (fac k : ℝ) ^ 2 := by nlinarith
    nlinarith
  exact div_le_div_of_nonneg_left (by positivity) hfacpos hden_ge

private lemma norm_g1_le (k : ℕ) (x : ℝ) :
    ‖g1 k x‖ ≤ |x| * ((x ^ 2) ^ k / (fac k : ℝ)) := by
  unfold g1
  rw [norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
  have hfacpos : (0 : ℝ) < (fac k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hden : (0 : ℝ) < 2 * (4 : ℝ) ^ k * (fac k : ℝ) * (fac (k + 1) : ℝ) := by
    positivity
  rw [abs_of_pos hden]
  have hpow : |x| ^ (2 * k + 1) = |x| * (x ^ 2) ^ k := by
    rw [pow_succ, pow_mul, sq_abs, mul_comm]
  rw [hpow, mul_div_assoc]
  have hfac1ge : (1 : ℝ) ≤ (fac (k + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k + 1)
  have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hden_ge : (fac k : ℝ) ≤
      2 * (4 : ℝ) ^ k * (fac k : ℝ) * (fac (k + 1) : ℝ) := by
    have h1 : (fac k : ℝ) ≤ 2 * (4 : ℝ) ^ k * (fac k : ℝ) := by nlinarith
    nlinarith
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) hfacpos hden_ge) (abs_nonneg x)

private lemma norm_g2_le (k : ℕ) (x : ℝ) :
    ‖g2 k x‖ ≤ (x ^ 2) ^ k / (fac k : ℝ) := by
  unfold g2
  rw [norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_pow]
  have h2k1 : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 := by positivity
  rw [abs_of_nonneg h2k1]
  have hfacpos : (0 : ℝ) < (fac k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hden : (0 : ℝ) < 2 * (4 : ℝ) ^ k * (fac k : ℝ) * (fac (k + 1) : ℝ) := by
    positivity
  rw [abs_of_pos hden]
  have hpow : |x| ^ (2 * k) = (x ^ 2) ^ k := by
    rw [pow_mul, sq_abs]
  rw [hpow]
  have hfac_eq : (fac (k + 1) : ℝ) = ((k : ℝ) + 1) * (fac k : ℝ) := by
    rw [fac_succ]
    push_cast
    ring
  have hfac_ge1 : (1 : ℝ) ≤ (fac k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  rw [div_le_div_iff₀ hden hfacpos]
  have hnum : (2 * (k : ℝ) + 1) * (fac k : ℝ) ≤
      2 * (4 : ℝ) ^ k * (fac k : ℝ) * (fac (k + 1) : ℝ) := by
    rw [hfac_eq]
    have h1 : 2 * (k : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by linarith
    have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have ha : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) * (fac k : ℝ) :=
      le_mul_of_one_le_right hk1 hfac_ge1
    have h2 : 2 * ((k : ℝ) + 1) ≤ 2 * (4 : ℝ) ^ k * (((k : ℝ) + 1) * (fac k : ℝ)) := by
      nlinarith
    nlinarith
  have hxk : 0 ≤ (x ^ 2) ^ k := by positivity
  nlinarith

private lemma summable_g0 (x : ℝ) : Summable (fun k => g0 k x) :=
  Summable.of_norm_bounded (summable_pow_div_factorial (x ^ 2)) (fun k => norm_g0_le k x)

private lemma summable_g1 (x : ℝ) : Summable (fun k => g1 k x) :=
  Summable.of_norm_bounded ((summable_pow_div_factorial (x ^ 2)).mul_left |x|)
    (fun k => norm_g1_le k x)

private lemma summable_g2 (x : ℝ) : Summable (fun k => g2 k x) :=
  Summable.of_norm_bounded (summable_pow_div_factorial (x ^ 2)) (fun k => norm_g2_le k x)

private lemma hasDerivAt_besselJ0 (x : ℝ) : HasDerivAt besselJ0 (besselJ0' x) x := by
  set R : ℝ := |x| + 1
  have hRpos : 0 < R := by
    have : 0 ≤ |x| := abs_nonneg x
    linarith
  let t : Set ℝ := Ioo (-R) R
  have h0_mem : (0 : ℝ) ∈ t := ⟨by linarith, by linarith⟩
  have hx_mem : x ∈ t := by
    have h1 : -|x| ≤ x := neg_abs_le x
    have h2 : x ≤ |x| := le_abs_self x
    exact ⟨by linarith, by linarith⟩
  let u : ℕ → ℝ := fun k =>
    match k with
    | 0 => 0
    | m + 1 => R * ((R ^ 2) ^ m / (fac m : ℝ))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (summable_pow_div_factorial (R ^ 2)).mul_left R
  have hbound : ∀ k y, y ∈ t → ‖g0' k y‖ ≤ u k := by
    intro k y hy
    have hyR : |y| ≤ R := abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    cases k with
    | zero =>
      simp [g0', u]
    | succ m =>
      simp only [g0', u]
      have h1 := norm_g1_le m y
      have hysq : y ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs y]
        exact pow_le_pow_left₀ (abs_nonneg y) hyR 2
      have hpow : (y ^ 2) ^ m ≤ (R ^ 2) ^ m := pow_le_pow_left₀ (sq_nonneg y) hysq m
      exact h1.trans (mul_le_mul hyR (div_le_div_of_nonneg_right hpow (by positivity))
        (by positivity) (le_of_lt hRpos))
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => hasDerivAt_g0 k y) hbound h0_mem (summable_g0 0) hx_mem
  have htsum : (∑' k : ℕ, g0' k x) = besselJ0' x := by
    have hsum' : Summable (fun k => g0' k x) :=
      Summable.of_norm_bounded hu (fun k => hbound k x hx_mem)
    rw [hsum'.tsum_eq_zero_add]
    simp [g0', besselJ0']
  rw [htsum] at hd
  exact hd

private lemma hasDerivAt_besselJ0' (x : ℝ) : HasDerivAt besselJ0' (besselJ0'' x) x := by
  set R : ℝ := |x| + 1
  have hRpos : 0 < R := by
    have : 0 ≤ |x| := abs_nonneg x
    linarith
  let t : Set ℝ := Ioo (-R) R
  have h0_mem : (0 : ℝ) ∈ t := ⟨by linarith, by linarith⟩
  have hx_mem : x ∈ t := by
    have h1 : -|x| ≤ x := neg_abs_le x
    have h2 : x ≤ |x| := le_abs_self x
    exact ⟨by linarith, by linarith⟩
  let u : ℕ → ℝ := fun k => (R ^ 2) ^ k / (fac k : ℝ)
  have hu : Summable u := summable_pow_div_factorial (R ^ 2)
  have hbound : ∀ k y, y ∈ t → ‖g2 k y‖ ≤ u k := by
    intro k y hy
    have hyR : |y| ≤ R := abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have hysq : y ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ (abs_nonneg y) hyR 2
    have hpow : (y ^ 2) ^ k ≤ (R ^ 2) ^ k := pow_le_pow_left₀ (sq_nonneg y) hysq k
    exact (norm_g2_le k y).trans (div_le_div_of_nonneg_right hpow (by positivity))
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => hasDerivAt_g1 k y) hbound h0_mem (summable_g1 0) hx_mem

private lemma bessel_ode (x : ℝ) :
    x * besselJ0'' x + besselJ0' x + x * besselJ0 x = 0 := by
  have hs0 := (summable_g0 x).mul_left x
  have hs1 := summable_g1 x
  have hs2 := (summable_g2 x).mul_left x
  rw [besselJ0_eq_tsum, besselJ0', besselJ0'', ← tsum_mul_left, ← tsum_mul_left,
    ← (hs2.tsum_add hs1), ← ((hs2.add hs1).tsum_add hs0)]
  have hterm : ∀ k : ℕ, x * g2 k x + g1 k x + x * g0 k x = 0 := by
    intro k
    rw [g0_eq]
    unfold g1 g2
    have hfac : (fac (k + 1) : ℝ) = ((k : ℝ) + 1) * (fac k : ℝ) := by
      rw [fac_succ]
      push_cast
      ring
    have hk : (fac k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk1 : (fac (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    rw [hfac] at hk1 ⊢
    rw [pow_succ (-1 : ℝ), pow_succ x]
    field_simp
    ring
  simp [hterm]

private lemma besselJ0_one_pos : (2 : ℝ) / 3 ≤ besselJ0 1 := by
  rw [besselJ0_eq_tsum, (summable_g0 1).tsum_eq_zero_add]
  have hg00 : g0 0 1 = 1 := by simp [g0]
  rw [hg00]
  have hgeom : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1)) := by
    have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    exact (summable_nat_add_iff 1).mpr h
  have hle : ∀ k : ℕ, ‖g0 (k + 1) 1‖ ≤ (1 / 4 : ℝ) ^ (k + 1) := by
    intro k
    rw [g0_eq, one_pow, mul_one, norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow]
    have hden : (0 : ℝ) < (4 : ℝ) ^ (k + 1) * (fac (k + 1) : ℝ) ^ 2 := by positivity
    rw [abs_of_pos hden, one_div, one_div, inv_pow]
    have hfac1 : (1 : ℝ) ≤ (fac (k + 1) : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (fac (k + 1) : ℝ) := by
        exact_mod_cast Nat.factorial_pos (k + 1)
      nlinarith
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (k + 1) := by positivity
    rw [inv_le_inv₀ hden h4pos]
    exact le_mul_of_one_le_right (le_of_lt h4pos) hfac1
  have hsum_norm : ‖∑' k : ℕ, g0 (k + 1) 1‖ ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) :=
    (norm_tsum_le_tsum_norm ((summable_g0 1).comp_injective Nat.succ_injective).norm).trans
      (Summable.tsum_le_tsum hle
        ((summable_g0 1).comp_injective Nat.succ_injective).norm hgeom)
  have hgeom_val : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1)) = 1 / 3 := by
    have hsum : (∑' k : ℕ, (1 / 4 : ℝ) ^ k) = (1 - 1 / 4 : ℝ)⁻¹ :=
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)
    have hshift : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1)) = (1 / 4 : ℝ) * ∑' k : ℕ, (1 / 4 : ℝ) ^ k := by
      simp_rw [pow_succ']
      exact tsum_mul_left
    rw [hshift, hsum]
    norm_num
  rw [hgeom_val, norm_eq_abs] at hsum_norm
  linarith [(abs_le.mp hsum_norm).1]

/-!
## 2. Energy bounds for `u(x) = √x * J_0(x)`
-/

private noncomputable def uFun (x : ℝ) : ℝ := sqrt x * besselJ0 x

private noncomputable def uFun' (x : ℝ) : ℝ :=
  (2 * sqrt x)⁻¹ * besselJ0 x + sqrt x * besselJ0' x

private noncomputable def uFun'' (x : ℝ) : ℝ :=
  -(4 * x * sqrt x)⁻¹ * besselJ0 x + (sqrt x)⁻¹ * besselJ0' x +
    sqrt x * besselJ0'' x

private lemma hasDerivAt_uFun {x : ℝ} (hx : 0 < x) :
    HasDerivAt uFun (uFun' x) x := by
  have h1 : HasDerivAt sqrt (2 * sqrt x)⁻¹ x := by
    simpa [one_div] using hasDerivAt_sqrt hx.ne'
  have h2 := hasDerivAt_besselJ0 x
  exact h1.mul h2

private lemma hasDerivAt_uFun' {x : ℝ} (hx : 0 < x) :
    HasDerivAt uFun' (uFun'' x) x := by
  have hs : HasDerivAt sqrt (2 * sqrt x)⁻¹ x := by
    simpa [one_div] using hasDerivAt_sqrt hx.ne'
  have hs_ne : sqrt x ≠ 0 := (sqrt_pos.mpr hx).ne'
  have h2s_ne : 2 * sqrt x ≠ 0 := by positivity
  have hinv : HasDerivAt (fun y => (2 * sqrt y)⁻¹) (-(4 * x * sqrt x)⁻¹) x := by
    have h2s : HasDerivAt (fun y => 2 * sqrt y) (2 * (2 * sqrt x)⁻¹) x :=
      hs.const_mul 2
    refine (h2s.inv h2s_ne).congr_deriv ?_
    have hsq : sqrt x * sqrt x = x := mul_self_sqrt (le_of_lt hx)
    have hx_ne : x ≠ 0 := hx.ne'
    field_simp
    nlinarith [hsq]
  have hterm1 := hinv.mul (hasDerivAt_besselJ0 x)
  have hterm2 := hs.mul (hasDerivAt_besselJ0' x)
  refine (hterm1.add hterm2).congr_deriv ?_
  unfold uFun''
  field_simp
  ring

private lemma uFun_ode {x : ℝ} (hx : 0 < x) :
    uFun'' x + uFun x = -uFun x / (4 * x ^ 2) := by
  unfold uFun uFun''
  have hode := bessel_ode x
  have hs_ne : sqrt x ≠ 0 := (sqrt_pos.mpr hx).ne'
  have hx_ne : x ≠ 0 := hx.ne'
  have hsq : sqrt x ^ 2 = x := sq_sqrt (le_of_lt hx)
  field_simp
  rw [hsq]
  linear_combination 4 * x ^ 2 * hode

private noncomputable def energy (x : ℝ) : ℝ := uFun x ^ 2 + uFun' x ^ 2

private lemma hasDerivAt_energy {x : ℝ} (hx : 0 < x) :
    HasDerivAt energy (-(uFun x * uFun' x) / (2 * x ^ 2)) x := by
  have h1 : HasDerivAt (fun y => uFun y ^ 2) (2 * uFun x ^ (2 - 1) * uFun' x) x :=
    (hasDerivAt_uFun hx).pow 2
  have h2 : HasDerivAt (fun y => uFun' y ^ 2) (2 * uFun' x ^ (2 - 1) * uFun'' x) x :=
    (hasDerivAt_uFun' hx).pow 2
  refine (h1.add h2).congr_deriv ?_
  have hode := uFun_ode hx
  have hx_ne : x ≠ 0 := hx.ne'
  have hpow1 : (2 : ℕ) - 1 = 1 := rfl
  rw [hpow1, pow_one, pow_one]
  have hcomb : 2 * uFun x * uFun' x + 2 * uFun' x * uFun'' x =
      2 * uFun' x * (uFun'' x + uFun x) := by ring
  rw [hcomb, hode]
  field_simp
  ring

private lemma hasDerivAt_inv_four_mul {x : ℝ} (hx : 0 < x) :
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

private lemma energy_bounds :
    ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ ∀ x : ℝ, 1 ≤ x → c1 ≤ energy x ∧ energy x ≤ c2 := by
  have hE1_pos : 0 < energy 1 := by
    unfold energy uFun
    rw [sqrt_one, one_mul]
    have hJ1 : (2 : ℝ) / 3 ≤ besselJ0 1 := besselJ0_one_pos
    nlinarith [sq_nonneg (uFun' 1)]
  refine ⟨exp (-(1 / 4 : ℝ)) * energy 1, exp (1 / 4 : ℝ) * energy 1,
    by positivity, by positivity, ?_⟩
  have hF_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun y => exp (1 / (4 * y)) * energy y)
        (exp (1 / (4 * x)) * -(1 / (4 * x ^ 2)) * energy x +
          exp (1 / (4 * x)) * (-(uFun x * uFun' x) / (2 * x ^ 2))) x := by
    intro x hxpos
    exact (hasDerivAt_inv_four_mul hxpos).exp.mul (hasDerivAt_energy hxpos)
  have hG_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun y => exp (-(1 / (4 * y))) * energy y)
        (exp (-(1 / (4 * x))) * (1 / (4 * x ^ 2)) * energy x +
          exp (-(1 / (4 * x))) * (-(uFun x * uFun' x) / (2 * x ^ 2))) x := by
    intro x hxpos
    have hneg : HasDerivAt (fun y : ℝ => -(1 / (4 * y))) (1 / (4 * x ^ 2)) x :=
      (hasDerivAt_inv_four_mul hxpos).neg.congr_deriv (neg_neg _)
    exact hneg.exp.mul (hasDerivAt_energy hxpos)
  have hF_anti : AntitoneOn (fun x => exp (1 / (4 * x)) * energy x) (Ici 1) := by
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
      have hexp : 0 < exp (1 / (4 * x)) := exp_pos _
      have hsq : 0 ≤ (uFun x + uFun' x) ^ 2 := sq_nonneg _
      have hx2 : 0 < 4 * x ^ 2 := by positivity
      have hrewrite : exp (1 / (4 * x)) * -(1 / (4 * x ^ 2)) * energy x +
          exp (1 / (4 * x)) * (-(uFun x * uFun' x) / (2 * x ^ 2)) =
          -(exp (1 / (4 * x)) * (uFun x + uFun' x) ^ 2 / (4 * x ^ 2)) := by
        unfold energy
        field_simp
        ring
      rw [hrewrite]
      exact neg_nonpos.mpr (by positivity)
  have hG_mono : MonotoneOn (fun x => exp (-(1 / (4 * x))) * energy x) (Ici 1) := by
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
      have hexp : 0 < exp (-(1 / (4 * x))) := exp_pos _
      have hsq : 0 ≤ (uFun x - uFun' x) ^ 2 := sq_nonneg _
      have hx2 : 0 < 4 * x ^ 2 := by positivity
      have hrewrite : exp (-(1 / (4 * x))) * (1 / (4 * x ^ 2)) * energy x +
          exp (-(1 / (4 * x))) * (-(uFun x * uFun' x) / (2 * x ^ 2)) =
          exp (-(1 / (4 * x))) * (uFun x - uFun' x) ^ 2 / (4 * x ^ 2) := by
        unfold energy
        field_simp
        ring
      rw [hrewrite]
      positivity
  intro x hx
  have hEx_nonneg : 0 ≤ energy x := by
    unfold energy
    positivity
  have hupper : energy x ≤ exp (1 / 4 : ℝ) * energy 1 := by
    have h1 : exp (1 / (4 * x)) * energy x ≤ exp (1 / (4 * 1)) * energy 1 :=
      hF_anti (self_mem_Ici) hx hx
    have hge1 : 1 ≤ exp (1 / (4 * x)) := one_le_exp (by positivity)
    have h2 : energy x ≤ exp (1 / (4 * x)) * energy x :=
      le_mul_of_one_le_left hEx_nonneg hge1
    simpa [mul_one] using h2.trans h1
  have hlower : exp (-(1 / 4 : ℝ)) * energy 1 ≤ energy x := by
    have h1 : exp (-(1 / (4 * 1))) * energy 1 ≤ exp (-(1 / (4 * x))) * energy x :=
      hG_mono (self_mem_Ici) hx hx
    have hle1 : exp (-(1 / (4 * x))) ≤ 1 :=
      exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h2 : exp (-(1 / (4 * x))) * energy x ≤ energy x :=
      mul_le_of_le_one_left hEx_nonneg hle1
    simpa [mul_one] using h1.trans h2
  exact ⟨hlower, hupper⟩

/-!
## 3. Complexified phase convergence and asymptotic formula for `besselJ0`
-/

private noncomputable def zFun (x : ℝ) : ℂ :=
  qexp (-(x : ℂ) * ci) * ((uFun' x : ℂ) + (uFun x : ℂ) * ci)

private noncomputable def zFun' (x : ℝ) : ℂ :=
  qexp (-(x : ℂ) * ci) * (-(uFun x : ℂ) / (4 * (x : ℂ) ^ 2))

private lemma hasDerivAt_zFun {x : ℝ} (hx : 0 < x) : HasDerivAt zFun (zFun' x) x := by
  have h_ofReal : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) x :=
    Complex.ofRealCLM.hasDerivAt
  have hexp_arg : HasDerivAt (fun y : ℝ => -(y : ℂ) * ci) (-ci) x := by
    have h1 := h_ofReal.neg.mul_const ci
    simpa using h1
  have hexp : HasDerivAt (fun y : ℝ => qexp (-(y : ℂ) * ci))
      (qexp (-(x : ℂ) * ci) * (-ci)) x :=
    hexp_arg.cexp
  have hu : HasDerivAt (fun y : ℝ => (uFun y : ℂ)) (uFun' x : ℂ) x :=
    (hasDerivAt_uFun hx).ofReal_comp
  have hu' : HasDerivAt (fun y : ℝ => (uFun' y : ℂ)) (uFun'' x : ℂ) x :=
    (hasDerivAt_uFun' hx).ofReal_comp
  have hcomb : HasDerivAt (fun y : ℝ => (uFun' y : ℂ) + (uFun y : ℂ) * ci)
      ((uFun'' x : ℂ) + (uFun' x : ℂ) * ci) x :=
    hu'.add (hu.mul_const ci)
  refine (hexp.mul hcomb).congr_deriv ?_
  unfold zFun'
  have hode : (uFun'' x : ℂ) + (uFun x : ℂ) = -(uFun x : ℂ) / (4 * (x : ℂ) ^ 2) := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) (uFun_ode hx)
    simpa using h
  calc
    qexp (-(x : ℂ) * ci) * -ci *
          ((uFun' x : ℂ) + (uFun x : ℂ) * ci) +
        qexp (-(x : ℂ) * ci) * ((uFun'' x : ℂ) + (uFun' x : ℂ) * ci)
      = qexp (-(x : ℂ) * ci) * ((uFun'' x : ℂ) + (uFun x : ℂ)) := by
        ring_nf
        rw [Complex.I_sq]
        ring
    _ = qexp (-(x : ℂ) * ci) * (-(uFun x : ℂ) / (4 * (x : ℂ) ^ 2)) := by
        rw [hode]

private lemma norm_zFun (x : ℝ) : ‖zFun x‖ = sqrt (energy x) := by
  unfold zFun energy
  rw [norm_mul]
  have h1 : ‖qexp (-(x : ℂ) * ci)‖ = 1 := by
    have : -(x : ℂ) * ci = ((-x : ℝ) : ℂ) * ci := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [h1, one_mul, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, zero_add]
  ring_nf

private lemma besselJ0_asymptotic :
    ∃ R φ M : ℝ, 0 < R ∧ 0 ≤ M ∧
      ∀ x : ℝ, 1 ≤ x → |sqrt x * besselJ0 x - R * sin (x + φ)| ≤ M / x := by
  obtain ⟨c1, c2, hc1, hc2, hE⟩ := energy_bounds
  set M : ℝ := sqrt c2 / 4
  have hM_nonneg : 0 ≤ M := by positivity
  have hnorm_deriv : ∀ t : ℝ, 1 ≤ t → ‖zFun' t‖ ≤ M / t ^ 2 := by
    intro t ht
    unfold zFun'
    rw [norm_mul]
    have h1 : ‖qexp (-(t : ℂ) * ci)‖ = 1 := by
      have : -(t : ℂ) * ci = ((-t : ℝ) : ℂ) * ci := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul, norm_div, norm_neg, Complex.norm_real, norm_eq_abs,
      norm_mul, norm_pow, Complex.norm_real, norm_eq_abs]
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4, abs_of_pos htpos]
    have hu_le : |uFun t| ≤ sqrt c2 := by
      have hsq : uFun t ^ 2 ≤ c2 := by
        have hEt := (hE t ht).2
        unfold energy at hEt
        nlinarith [sq_nonneg (uFun' t)]
      rw [← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt hsq
    calc |uFun t| / (4 * t ^ 2)
        ≤ sqrt c2 / (4 * t ^ 2) := div_le_div_of_nonneg_right hu_le (by positivity)
      _ = M / t ^ 2 := by simp [M, div_div]
  have hz_diff : ∀ x y : ℝ, 1 ≤ x → x ≤ y → ‖zFun y - zFun x‖ ≤ M / x := by
    intro x y hx hxy
    have hcont_u : ContinuousOn uFun (uIcc x y) := by
      intro t ht
      rw [uIcc_of_le hxy] at ht
      have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (hx.trans ht.1)
      exact (hasDerivAt_uFun htpos).continuousAt.continuousWithinAt
    have hcont_z' : ContinuousOn zFun' (uIcc x y) := by
      unfold zFun'
      have h1 : ContinuousOn (fun t : ℝ => qexp (-(t : ℂ) * ci)) (uIcc x y) :=
        ((Complex.continuous_ofReal.neg.mul continuous_const).cexp).continuousOn
      have h2 : ContinuousOn (fun t : ℝ => -(uFun t : ℂ)) (uIcc x y) :=
        (Complex.continuous_ofReal.comp_continuousOn hcont_u).neg
      have h3 : ContinuousOn (fun t : ℝ => 4 * (t : ℂ) ^ 2) (uIcc x y) :=
        (continuous_const.mul (Complex.continuous_ofReal.pow 2)).continuousOn
      have hne : ∀ t ∈ uIcc x y, 4 * (t : ℂ) ^ 2 ≠ 0 := by
        intro t ht
        rw [uIcc_of_le hxy] at ht
        have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (hx.trans ht.1)
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr htpos.ne'))
      exact h1.mul (h2.div h3 hne)
    have hint_z' : IntervalIntegrable zFun' volume x y :=
      hcont_z'.intervalIntegrable
    have hftc : ∫ t in x..y, zFun' t = zFun y - zFun x := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht
        rw [uIcc_of_le hxy] at ht
        exact hasDerivAt_zFun (lt_of_lt_of_le zero_lt_one (hx.trans ht.1))
      · exact hint_z'
    have hcont_rhs : ContinuousOn (fun t : ℝ => M / t ^ 2) (uIcc x y) := by
      refine continuousOn_const.div (continuous_pow 2).continuousOn ?_
      intro t ht
      rw [uIcc_of_le hxy] at ht
      exact pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one (hx.trans ht.1)).ne'
    have hint_rhs : IntervalIntegrable (fun t : ℝ => M / t ^ 2) volume x y :=
      hcont_rhs.intervalIntegrable
    have hftc_rhs : ∫ t in x..y, (M / t ^ 2) = (-M / y) - (-M / x) := by
      have hfun_eq : (fun s : ℝ => -M / s) = (fun s : ℝ => (-M) * s⁻¹) := by
        ext s
        exact div_eq_mul_inv (-M) s
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => -M / s)
      · intro t ht
        rw [uIcc_of_le hxy] at ht
        have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (hx.trans ht.1)
        rw [hfun_eq]
        refine ((hasDerivAt_inv htpos.ne').const_mul (-M)).congr_deriv ?_
        ring_nf
      · exact hint_rhs
    have hnorm_le : ‖∫ t in x..y, zFun' t‖ ≤ ∫ t in x..y, ‖zFun' t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hxy
    have hmono : ∫ t in x..y, ‖zFun' t‖ ≤ ∫ t in x..y, (M / t ^ 2) :=
      intervalIntegral.integral_mono_on hxy hint_z'.norm hint_rhs
        (fun t ht => hnorm_deriv t (hx.trans ht.1))
    rw [← hftc]
    have hypos : 0 < y := lt_of_lt_of_le zero_lt_one (hx.trans hxy)
    have hfinal : (-M / y) - (-M / x) ≤ M / x := by
      have : 0 ≤ M / y := by positivity
      linarith [neg_div y M, neg_div x M]
    exact hnorm_le.trans (hmono.trans (hftc_rhs ▸ hfinal))
  have hcauchy : CauchySeq (fun n : ℕ => zFun ((n : ℝ) + 1)) := by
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
  have hL_norm_ge : sqrt c1 ≤ ‖L‖ := by
    have hnorm_tend : Tendsto (fun n : ℕ => ‖zFun ((n : ℝ) + 1)‖) atTop (nhds ‖L‖) :=
      hL.norm
    exact ge_of_tendsto hnorm_tend (Eventually.of_forall fun n => by
      rw [norm_zFun]
      exact sqrt_le_sqrt (hE ((n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])).1)
  have hR_pos : 0 < ‖L‖ := lt_of_lt_of_le (sqrt_pos.mpr hc1) hL_norm_ge
  have hdist_L : ∀ x : ℝ, 1 ≤ x → ‖zFun x - L‖ ≤ M / x := by
    intro x hx
    have htend : Tendsto (fun n : ℕ => ‖zFun ((n : ℝ) + 1) - zFun x‖)
        atTop (nhds ‖L - zFun x‖) :=
      (hL.sub tendsto_const_nhds).norm
    have hev : ∀ᶠ n : ℕ in atTop, ‖zFun ((n : ℝ) + 1) - zFun x‖ ≤ M / x := by
      obtain ⟨N, hN⟩ := exists_nat_ge x
      refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have hxn : x ≤ (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact hz_diff x ((n : ℝ) + 1) hx hxn
    rw [norm_sub_rev]
    exact le_of_tendsto htend hev
  refine ⟨‖L‖, Complex.arg L, M, hR_pos, hM_nonneg, ?_⟩
  intro x hx
  have hmul : qexp ((x : ℂ) * ci) * (zFun x - L) =
      ((uFun' x : ℂ) + (uFun x : ℂ) * ci) -
        (‖L‖ : ℂ) * qexp (((x + Complex.arg L : ℝ) : ℂ) * ci) := by
    unfold zFun
    rw [mul_sub, ← mul_assoc, ← Complex.exp_add]
    have h0 : (x : ℂ) * ci + -(x : ℂ) * ci = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]
    congr 1
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I L]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have him : (qexp ((x : ℂ) * ci) * (zFun x - L)).im =
      sqrt x * besselJ0 x - ‖L‖ * sin (x + Complex.arg L) := by
    rw [hmul]
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, zero_mul, add_zero,
      zero_add, Complex.exp_ofReal_mul_I_im, uFun]
  have hnorm_eq : ‖qexp ((x : ℂ) * ci) * (zFun x - L)‖ = ‖zFun x - L‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc |sqrt x * besselJ0 x - ‖L‖ * sin (x + Complex.arg L)|
      = |(qexp ((x : ℂ) * ci) * (zFun x - L)).im| := by rw [him]
    _ ≤ ‖qexp ((x : ℂ) * ci) * (zFun x - L)‖ := Complex.abs_im_le_norm _
    _ = ‖zFun x - L‖ := hnorm_eq
    _ ≤ M / x := hdist_L x hx

/-!
## 4. Elementary pigeonhole density of `θ₀ + k * d (mod 2π)` via `irrational_pi`
-/

private lemma exists_nat_sin_gt (d : ℕ) (hd : 0 < d) (θ₀ : ℝ) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ (1 : ℝ) / 2 < sin (θ₀ + (k : ℝ) * (d : ℝ)) := by
  set α : ℝ := (d : ℝ) / (2 * π)
  have hpi_pos : 0 < π := pi_pos
  have hα_irr : Irrational α := by
    intro ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by
      intro h0
      rw [h0, Rat.cast_zero] at hq
      have hα_pos : 0 < α := by positivity
      linarith
    have hpi_rat : (((d : ℚ) / (2 * q) : ℚ) : ℝ) = π := by
      have hq' : (q : ℝ) * (2 * π) = (d : ℝ) := by
        have := (div_eq_iff (by positivity : (2 * π) ≠ 0)).mp hq.symm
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
  set y0 : ℝ := (θ₀ + (N : ℝ) * (d : ℝ)) / (2 * π)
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
      · have h1 : ((t : ℝ) - 1) * (-δ) ≤ y0 - ((n : ℝ) + 1 / 4) :=
          (le_div_iff₀ hnd_pos).mp ht_hi
        linarith
      · have h1 : y0 - ((n : ℝ) + 1 / 4) < (t : ℝ) * (-δ) :=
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
      · have h1 : ((n : ℝ) + 1 / 8) - y0 < (t : ℝ) * δ :=
          (div_lt_iff₀ hδ_p).mp ht_lo
        linarith
      · have h1 : ((t : ℝ) - 1) * δ ≤ ((n : ℝ) + 1 / 8) - y0 :=
          (le_div_iff₀ hδ_p).mp ht_hi
        linarith
  obtain ⟨t, n, hlo, hhi⟩ := hhit
  set k : ℕ := N + t * s
  refine ⟨k, Nat.le_add_right N (t * s), ?_⟩
  set r : ℤ := n + (t : ℤ) * m
  set ψ : ℝ := θ₀ + (k : ℝ) * (d : ℝ) - (r : ℝ) * (2 * π)
  have hψ_eq : ψ = (y0 + (t : ℝ) * δ - (n : ℝ)) * (2 * π) := by
    simp only [ψ, k, r, y0, δ, α]
    push_cast
    have h2pi : (2 * π) ≠ 0 := by positivity
    field_simp
    ring
  have hψ_lo : π / 4 < ψ := by
    rw [hψ_eq]
    nlinarith [hlo, hpi_pos]
  have hψ_hi : ψ < π / 2 := by
    rw [hψ_eq]
    nlinarith [hhi, hpi_pos]
  have hsin_eq : sin (θ₀ + (k : ℝ) * (d : ℝ)) = sin ψ := by
    have harg : θ₀ + (k : ℝ) * (d : ℝ) = ψ + (r : ℝ) * (2 * π) := by
      simp [ψ]
    rw [harg, sin_add_int_mul_two_pi]
  rw [hsin_eq]
  have hmono : sin (π / 4) < sin ψ := by
    apply strictMonoOn_sin
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, le_of_lt hψ_hi⟩
    · exact hψ_lo
  have hsin_pi4 : (1 : ℝ) / 2 < sin (π / 4) := by
    rw [sin_pi_div_four]
    have hsqrt2 : (1 : ℝ) < sqrt 2 := by
      rw [lt_sqrt (by norm_num)]
      norm_num
    linarith
  exact hsin_pi4.trans hmono

private lemma exists_nat_sin_lt (d : ℕ) (hd : 0 < d) (θ₀ : ℝ) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ sin (θ₀ + (k : ℝ) * (d : ℝ)) < -((1 : ℝ) / 2) := by
  obtain ⟨k, hk, hsin⟩ := exists_nat_sin_gt d hd (θ₀ + π) N
  refine ⟨k, hk, ?_⟩
  have heq : θ₀ + π + (k : ℝ) * (d : ℝ) = θ₀ + (k : ℝ) * (d : ℝ) + π := by ring
  rw [heq, sin_add_pi] at hsin
  linarith

/-!
## 5. Well-definedness of `a046960` and disproof of the linear recurrence
-/

private lemma a046960_step_nonempty (a : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, a < m ∧ 0 < besselJ0 m ∧ besselJ0 m < ε := by
  obtain ⟨R, φ, M, hR, hM, hasymp⟩ := besselJ0_asymptotic
  obtain ⟨N1, hN1⟩ := exists_nat_gt (4 * M / R)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (((R + M) / ε) ^ 2)
  set N : ℕ := max (max (a + 1) 1) (max N1 N2)
  obtain ⟨m, hmN, hsin⟩ := exists_nat_sin_gt 1 Nat.one_pos φ N
  have hm_a : a < m := by omega
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hmpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm1
  have hsqrtm_pos : 0 < sqrt (m : ℝ) := sqrt_pos.mpr hmpos
  have hsin' : (1 : ℝ) / 2 < sin ((m : ℝ) + φ) := by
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
  have hlo : R * sin ((m : ℝ) + φ) - M / (m : ℝ) ≤ sqrt (m : ℝ) * besselJ0 m := by
    linarith [(abs_le.mp habs).1]
  have hhi : sqrt (m : ℝ) * besselJ0 m ≤ R * sin ((m : ℝ) + φ) + M / (m : ℝ) := by
    linarith [(abs_le.mp habs).2]
  have hJ_pos : 0 < besselJ0 m := by
    have hprod_pos : 0 < sqrt (m : ℝ) * besselJ0 m := by nlinarith
    exact pos_of_mul_pos_right hprod_pos (le_of_lt hsqrtm_pos)
  have hJ_lt : besselJ0 m < ε := by
    have hsin_le : sin ((m : ℝ) + φ) ≤ 1 := sin_le_one _
    have hM_le : M / (m : ℝ) ≤ M := div_le_self hM hm1
    have hprod_le : sqrt (m : ℝ) * besselJ0 m ≤ R + M := by nlinarith
    have hN2_le : (N2 : ℝ) ≤ (m : ℝ) := by
      have : N2 ≤ m := by omega
      exact_mod_cast this
    have hsq_lt : ((R + M) / ε) ^ 2 < (m : ℝ) := lt_of_lt_of_le hN2 hN2_le
    have hsqrt_gt : (R + M) / ε < sqrt (m : ℝ) := by
      rw [lt_sqrt (by positivity)]
      exact hsq_lt
    have hRM_lt : R + M < ε * sqrt (m : ℝ) := by
      rw [mul_comm]
      exact (div_lt_iff₀ hε).mp hsqrt_gt
    have hlt' : sqrt (m : ℝ) * besselJ0 m < sqrt (m : ℝ) * ε := by linarith
    exact lt_of_mul_lt_mul_left hlt' (le_of_lt hsqrtm_pos)
  exact ⟨m, hm_a, hJ_pos, hJ_lt⟩

private lemma a046960_pos_and_strictMono (n : ℕ) :
    0 < besselJ0 (a046960 n) ∧ a046960 n < a046960 (n + 1) := by
  have hpos : ∀ k : ℕ, 0 < besselJ0 (a046960 k) := by
    intro k
    induction k with
    | zero =>
      simp only [a046960, Nat.cast_one]
      linarith [besselJ0_one_pos]
    | succ k ih =>
      have hne : {m : ℕ | a046960 k < m ∧ 0 < besselJ0 m ∧ besselJ0 m < besselJ0 (a046960 k)}.Nonempty :=
        a046960_step_nonempty (a046960 k) (besselJ0 (a046960 k)) ih
      have hmem := Nat.sInf_mem hne
      simpa [a046960] using hmem.2.1
  have hpos_n := hpos n
  have hne : {m : ℕ | a046960 n < m ∧ 0 < besselJ0 m ∧ besselJ0 m < besselJ0 (a046960 n)}.Nonempty :=
    a046960_step_nonempty (a046960 n) (besselJ0 (a046960 n)) hpos_n
  have hmem := Nat.sInf_mem hne
  exact ⟨hpos_n, by simpa [a046960] using hmem.1⟩

private lemma disproof_core :
    ¬ (∀ n > 10, a046960 n + a046960 (n - 2) = 2 * a046960 (n - 1)) := by
  intro hmain
  set a9 : ℕ := a046960 9
  set a10 : ℕ := a046960 10
  have ha9_lt : a9 < a10 := (a046960_pos_and_strictMono 9).2
  set d : ℕ := a10 - a9
  have hd_pos : 0 < d := by omega
  have hlin : ∀ k : ℕ, a046960 (9 + k) = a9 + k * d := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k with
      | 0 => simp [a9]
      | 1 =>
        change a10 = a9 + 1 * d
        omega
      | j + 2 =>
        have hrec := hmain (9 + (j + 2)) (by omega)
        have h1 : 9 + (j + 2) - 2 = 9 + j := by omega
        have h2 : 9 + (j + 2) - 1 = 9 + (j + 1) := by omega
        rw [h1, h2] at hrec
        have ih0 := ih j (by omega)
        have ih1 := ih (j + 1) (by omega)
        rw [ih0, ih1] at hrec
        have : (j + 2) * d = j * d + 2 * d := by ring
        have : (j + 1) * d = j * d + d := by ring
        omega
  obtain ⟨R, φ, M, hR, hM, hasymp⟩ := besselJ0_asymptotic
  obtain ⟨N1, hN1⟩ := exists_nat_gt (4 * M / R)
  set N : ℕ := max N1 1
  obtain ⟨k, hkN, hsin⟩ := exists_nat_sin_lt d hd_pos ((a9 : ℝ) + φ) N
  set m : ℕ := a046960 (9 + k)
  have hm_eq : m = a9 + k * d := hlin k
  have hk_le_m : k ≤ m := by
    have hkd : k ≤ k * d := Nat.le_mul_of_pos_right k hd_pos
    omega
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hmpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm1
  have hsqrtm_pos : 0 < sqrt (m : ℝ) := sqrt_pos.mpr hmpos
  have hM_m : M / (m : ℝ) < R / 4 := by
    have hN1_le : (N1 : ℝ) ≤ (m : ℝ) := by
      have : N1 ≤ m := by omega
      exact_mod_cast this
    have hlt : 4 * M / R < (m : ℝ) := lt_of_lt_of_le hN1 hN1_le
    rw [div_lt_iff₀ hR] at hlt
    rw [div_lt_iff₀ hmpos]
    linarith
  have hsin' : sin ((m : ℝ) + φ) < -((1 : ℝ) / 2) := by
    have harg : (m : ℝ) + φ = (a9 : ℝ) + φ + (k : ℝ) * (d : ℝ) := by
      rw [hm_eq]
      push_cast
      ring
    rw [harg]
    exact hsin
  have habs := hasymp (m : ℝ) hm1
  have hhi : sqrt (m : ℝ) * besselJ0 m ≤ R * sin ((m : ℝ) + φ) + M / (m : ℝ) := by
    linarith [(abs_le.mp habs).2]
  have hprod_neg : sqrt (m : ℝ) * besselJ0 m < 0 := by nlinarith
  have hJ_pos : 0 < besselJ0 m := (a046960_pos_and_strictMono (9 + k)).1
  have hprod_pos : 0 < sqrt (m : ℝ) * besselJ0 m := mul_pos hsqrtm_pos hJ_pos
  linarith

end OMA.OEIS_A046960

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a046960.main) :=
  OMA.OEIS_A046960.disproof_core
