import OMAReductions.R_oeis_a184423_R1

/-!
# OEIS A184423, reduction R1 H1

Credit: AI agents by Baris Ari
GitHub: @barislabs
Source: https://oeis.org/A184423/internal (Peter Bala, 28 June 2023).
Reduction: @IvanWest33.

For the exponential U of the initial logarithm, the ith logarithm is obtained by
substitution of the inverse of X/U^i. Prove a coefficient change-of-variable formula
using the derivative of a power, then apply it to verify the recurrence and closed form.
-/

open PowerSeries

namespace Oeis184423

private abbrev S := PowerSeries ℚ
private noncomputable abbrev D := PowerSeries.derivative ℚ

/-- Multiplication by X changes the derivative into degree-wise scaling. -/
private theorem coeff_X_derivative (F : S) (n : ℕ) :
    coeff n (X * D F) = (n : ℚ) * coeff n F := by
  cases n <;> simp [D, coeff_succ_X_mul, coeff_derivative, mul_comm]

/-- Substitution at a series of zero constant term preserves the constant coefficient. -/
private theorem const_subst {L : S} (hL : constantCoeff L = 0) (F : S) :
    constantCoeff (F.subst L) = constantCoeff F := by
  have hs := HasSubst.of_constantCoeff_zero' hL
  conv_lhs => rw [F.eq_X_mul_shift_add_const, subst_add hs, subst_mul hs, subst_X hs, subst_C]
  change constantCoeff (L * _ + C _) = _
  simp [hL]

/-- The logarithmic correction contributes zero in positive degree. -/
private theorem correction (V W : S) (h : V * W = 1) (k : ℕ) :
    coeff (k + 1) (W ^ (k + 1) * (1 - X * D W * V)) = 0 := by
  have hx : W ^ (k + 1) * (1 - X * D W * V) = W ^ (k + 1) - X * (W ^ k * D W) := by
    rw [mul_sub, mul_one, pow_succ]
    linear_combination -(X * W ^ k * D W) * h
  rw [hx, map_sub, coeff_succ_X_mul, sub_eq_zero]
  have hd : D (W ^ (k + 1)) = C ((k + 1 : ℕ) : ℚ) * (W ^ k * D W) := by
    simp [D]
  have hc := congrArg (coeff k) hd
  rw [coeff_derivative, coeff_C_mul, Nat.cast_succ, mul_comm] at hc
  exact mul_left_cancel₀ (by positivity : (k : ℚ) + 1 ≠ 0) hc

/-- Change variables from X to X/W, splitting off the constant term at each degree. -/
private theorem change_coeff (V W F : S) (hv : V * W = 1) (n : ℕ) :
    coeff n (F.subst (X * V) * (W ^ n * (1 - X * D W * V))) = coeff n F := by
  have hs : HasSubst ((X : S) * V) := HasSubst.X'.mul_left
  induction n generalizing F with
  | zero =>
    simp [coeff_zero_eq_constantCoeff_apply, const_subst (by simp : constantCoeff (X * V) = 0)]
  | succ n ih =>
    let B := 1 - X * D W * V
    let T := mk fun j ↦ coeff (j + 1) F
    have hF : F = X * T + C (constantCoeff F) := F.eq_X_mul_shift_add_const
    have hshift (H : S) : X * V * H * (W ^ (n + 1) * B) = X * (H * (W ^ n * B)) := by
      rw [pow_succ]
      linear_combination (X * H * W ^ n * B) * hv
    conv_lhs => rw [hF, subst_add hs, subst_mul hs, subst_X hs, subst_C]
    change coeff _ ((_ + C (constantCoeff F)) * _) = _
    rw [add_mul, map_add, coeff_C_mul, correction V W hv, mul_zero,
      add_zero, hshift, coeff_succ_X_mul, ih]
    exact coeff_mk _ _

/-- Lagrange inversion in its derivative form. -/
private theorem inverse_coeff (V W F G : S) (hv : V * W = 1) (hg : HasSubst G)
    (hleft : G.subst (X * V) = X) (n : ℕ) :
    (n : ℚ) * coeff n (F.subst G) = coeff n (X * D F * W ^ n) := by
  have hs : HasSubst ((X : S) * V) := HasSubst.X'.mul_left
  have hd : (D (F.subst G)).subst (X * V) * D (X * V) = D F := by
    rw [← derivative_subst hs, subst_comp_subst_apply hg hs, hleft, X_subst]
  have hprod : X * V * W = X := by rw [mul_assoc, hv, mul_one]
  have hdiff : D (X * V) * W = 1 - X * D W * V := by
    have ht := (derivative ℚ).leibniz ((X : S) * V) W
    rw [hprod, derivative_X] at ht
    change 1 = X * V * D W + W * D (X * V) at ht
    linear_combination -ht
  rw [← coeff_X_derivative, ← change_coeff V W (X * D (F.subst G)) hv n,
    subst_mul hs, subst_X hs, ← hdiff, ← hd]
  congr 1
  linear_combination (X * (D (F.subst G)).subst (X * V) * D (X * V) * W ^ n) * hv

/-- The exponential of a series with zero constant term. -/
private noncomputable def E (L : S) : S := (exp ℚ).subst L

/-- The exponential starts with one. -/
private theorem const_E {L : S} (hL : constantCoeff L = 0) :
    constantCoeff (E L) = 1 := by
  rw [E, const_subst hL, constantCoeff_exp]

/-- Differentiating a power of the exponential retains that power. -/
private theorem X_d_E_pow {L : S} (hL : constantCoeff L = 0) (i : ℕ) :
    X * D (E L ^ i) = C (i : ℚ) * (X * D L * E L ^ i) := by
  have he : D (E L) = D L * E L := by
    rw [D, E, derivative_subst (.of_constantCoeff_zero' hL), derivative_exp, mul_comm]
  obtain _ | i := i
  · simp [D]
  · rw [D, derivative_pow, Nat.succ_sub_one, he]
    simp only [map_natCast, pow_succ]
    push_cast
    ring

/-- The argument undone by the ith change of variables. -/
private noncomputable def P (L : S) (i : ℕ) : S := X * (E L)⁻¹ ^ i

/-- The linear coefficient of P is a unit. -/
private theorem linear_P {L : S} (hL : constantCoeff L = 0) (i : ℕ) :
    IsUnit (coeff 1 (P L i)) := by
  simp [P, coeff_succ_X_mul, constantCoeff_inv, const_E hL]

/-- The inverse for substitution of P. -/
private noncomputable def G (L : S) (hL : constantCoeff L = 0) (i : ℕ) : S :=
  (P L i).substInvOfIsUnit (linear_P hL i)

/-- The degree-k coefficient after the ith reversion. -/
private theorem coeff_G (F : S) {L : S} (hL : constantCoeff L = 0) (i k : ℕ) :
    (k : ℚ) * coeff k (F.subst (G L hL i)) = coeff k (X * D F * E L ^ (i * k)) := by
  have hp : constantCoeff (P L i) = 0 := by simp [P]
  have hinv : (E L)⁻¹ ^ i * E L ^ i = 1 := by
    rw [← mul_pow, PowerSeries.inv_mul_cancel _ (by simp [const_E hL]), one_pow]
  rw [pow_mul]
  exact inverse_coeff _ _ _ _ hinv (HasSubst.substInvOfIsUnit _ _)
    (subst_substInvOfIsUnit_left _ hp _) _

/-- Reversion at i = 0 leaves the initial logarithm unchanged. -/
private theorem G_zero (L : S) (hL : constantCoeff L = 0) :
    L.subst (G L hL 0) = L := by
  have h := subst_substInvOfIsUnit_left (P L 0) (by simp [P]) (linear_P hL 0)
  change (G L hL 0).subst (P L 0) = X at h
  simp only [P, pow_zero, mul_one, X_subst] at h
  rw [h, X_subst]

/-- The exponential transform advances the reversion index by one. -/
private theorem next_G (L : S) (hL : constantCoeff L = 0) (i k : ℕ) (hk : 0 < k) :
    coeff k (E (L.subst (G L hL i)) ^ k) / (k : ℚ) =
      coeff k (L.subst (G L hL (i + 1))) := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have hg : HasSubst (G L hL i) := HasSubst.substInvOfIsUnit _ _
  have he : E (L.subst (G L hL i)) = (E L).subst (G L hL i) :=
    (subst_comp_subst_apply (.of_constantCoeff_zero' hL) hg (exp ℚ)).symm
  rw [div_eq_iff hk', he, ← subst_pow hg]
  have h := coeff_G (E L ^ k) hL i k
  rw [X_d_E_pow hL, mul_assoc (C _), coeff_C_mul, mul_assoc (X * D L), ← pow_add,
    Nat.add_comm k, ← Nat.succ_mul, ← coeff_G L hL (i + 1) k] at h
  exact (mul_left_cancel₀ hk' h).trans (mul_comm _ _)

open OMA.S_oeis_a184423

/-- Integrate the positive-index coefficients with the logarithmic normalisation. -/
private def seriesOf (b : ℕ → ℚ) : S := mk fun k ↦ if k = 0 then 0 else b k / k

/-- The initial exponential and each iterate have logarithms with zero constant term. -/
private theorem const_seriesOf (b : ℕ → ℚ) : constantCoeff (seriesOf b) = 0 := by
  simp [seriesOf, ← coeff_zero_eq_constantCoeff_apply]

/-- The recurrence transforms the initial logarithm by successive reversion. -/
private theorem iterate_G (i : ℕ) :
    seriesOf (A i) = (seriesOf a).subst (G (seriesOf a) (const_seriesOf a) i) := by
  induction i with
  | zero => exact (G_zero _ _).symm
  | succ i ih =>
    ext k
    obtain _ | k := k
    · simp [coeff_zero_eq_constantCoeff_apply, const_seriesOf,
        const_subst (constantCoeff_substInvOfIsUnit _ _ (R := ℚ)), G]
    · rw [seriesOf, coeff_mk, if_neg (Nat.succ_ne_zero _)]
      change coeff _ (E (seriesOf (A i)) ^ (k + 1)) / _ = _
      rw [ih]
      exact next_G _ _ i (k + 1) (Nat.succ_pos _)

end Oeis184423

open PowerSeries Oeis184423 OMA.S_oeis_a184423

/-- Lagrange inversion gives the closed form for every positive iterate and degree. -/
theorem OMA.solution : OMA.R_oeis_a184423_R1.H1 := by
  intro i k hi hk
  have hL := const_seriesOf a
  have hk' : (k : ℚ) ≠ 0 := by positivity
  have ha : coeff k (seriesOf (A i)) = A i k / k := by simp [seriesOf, hk.ne']
  have hd := congrArg (coeff k) (X_d_E_pow hL (i * k))
  rw [coeff_X_derivative, coeff_C_mul, ← coeff_G _ hL i k, ← iterate_G, ha,
    ← mul_div_assoc, mul_div_cancel_left₀ _ hk', Nat.cast_mul] at hd
  change A i k = coeff k (E (seriesOf a) ^ (i * k)) / (i : ℚ)
  apply (eq_div_iff (by positivity : (i : ℚ) ≠ 0)).2
  apply mul_left_cancel₀ hk'
  linear_combination -hd
