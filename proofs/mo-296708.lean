import OMAStatements.S_mo_296708
import Mathlib

open ArithmeticFunction
open scoped BigOperators
open OMA.S_mo_296708

private lemma phase (N n j : ℕ) [NeZero N] : ZMod.stdAddChar ((n : ZMod N)*(j : ZMod N)) = Complex.exp (Complex.I * ((2 * Real.pi * n * ((j : ℝ)/N) : ℝ) : ℂ)) := by
  have h := ZMod.stdAddChar_coe (N := N) ((n:ℤ)*j)
  push_cast at h
  rw [h]
  push_cast
  congr 1 <;> ring

private lemma transform (X N j : ℕ) [NeZero N] : ZMod.dft (coefficients X N) (-(j : ZMod N)) = expSum X ((j : ℝ)/N) := by
  classical
  simp only [ZMod.dft_apply, mul_neg, neg_neg, coefficients, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold expSum
  apply Finset.sum_congr rfl
  intro n hn
  simp [phase, mul_comm (Complex.exp _)]

private lemma diff (X : ℕ) (a b : ℝ) (hab : a ≤ b) : |‖expSum X b‖ - ‖expSum X a‖| ≤ slopeBound X * (b-a) := by
  apply (abs_norm_sub_norm_le _ _).trans
  unfold expSum slopeBound
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n hn
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc |Λ n|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  let k : ℝ := 2 * Real.pi * n
  let f := fun x : ℝ => Complex.exp (Complex.I * ((k*x : ℝ) : ℂ))
  have der (x : ℝ) : HasDerivAt f (f x * (Complex.I * (k : ℂ))) x := by
    dsimp [f]
    push_cast
    have hd : HasDerivAt (fun t : ℝ => Complex.I * ((k:ℂ) * (t:ℂ))) (Complex.I * (k:ℂ)) x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (k:ℂ)).const_mul Complex.I
    simpa [mul_comm] using hd.cexp
  apply norm_image_sub_le_of_norm_deriv_le_segment' (fun x _ => (der x).hasDerivWithinAt) _ b ⟨hab, le_rfl⟩
  intro x hx
  simp [f, Complex.norm_exp, k, abs_of_pos Real.pi_pos]



open OMA.S_mo_296708

theorem OMA.solution : type_of% @OMA.S_mo_296708.main := by
  intro X N inst
  refine ⟨fun j => transform X N j, ?_⟩
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let a := fun j : ℕ => (j:ℝ)/N
  let f := fun t => ‖expSum X t‖
  have hc : Continuous f := by unfold f expSum; fun_prop
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N) (fun k _ => hc.intervalIntegrable (a k) (a (k+1))) (μ := MeasureTheory.volume)
  have hstep (j : ℕ) : a (j+1)-a j = 1/N := by simp [a, add_div]
  have hmono (j : ℕ) : a j ≤ a (j+1) := by have := hstep j; linarith [one_div_pos.mpr hN]
  have he (j : ℕ) : |(∫ t in a j..a (j+1), f t) - f (a j)/N| ≤ (slopeBound X/N)*(1/N) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => f t - f (a j)) (C := slopeBound X/N) (a := a j) (b := a (j+1)) (by
      intro t ht
      rw [Set.uIoc_of_le (hmono j)] at ht
      apply (diff X _ _ ht.1.le).trans
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (by unfold slopeBound; positivity)
      linarith [ht.2, hstep j])
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable ..) (continuous_const.intervalIntegrable ..), intervalIntegral.integral_const, hstep, abs_of_pos (one_div_pos.mpr hN), Real.norm_eq_abs, smul_eq_mul] at h
    simpa [div_eq_mul_inv, mul_comm] using h
  rw [show a 0 = 0 by simp [a], show a N = 1 by simp [a, hN.ne']] at hs
  change |(∫ t in (0:ℝ)..1, f t) - (∑ j ∈ Finset.range N, f (a j))/N| ≤ _
  rw [← hs, Finset.sum_div, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range N, (slopeBound X/N)*(1/N) := Finset.sum_le_sum fun j _ => he j
    _ = slopeBound X/N := by simp; field_simp
