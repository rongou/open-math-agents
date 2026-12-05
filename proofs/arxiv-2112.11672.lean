import OMAStatements.S_arxiv_2112_11672
import Mathlib

namespace OMAaux2112

open PowerSeries OMA.S_arxiv_2112_11672

lemma exp_mul_exp_neg (L : PowerSeries ℂ) (hL : constantCoeff L = 0) :
    exponential L * exponential (-L) = 1 := by
  have hs : HasSubst L := HasSubst.of_constantCoeff_zero' hL
  have hX : HasSubst ((-1 : ℂ) • (X : PowerSeries ℂ)) := HasSubst.smul_X' _
  have h1 : exponential (-L) = (evalNegHom (PowerSeries.exp ℂ)).subst L := by
    unfold exponential
    rw [evalNegHom, rescale_eq_subst, subst_comp_subst_apply hX hs, subst_smul hs, subst_X hs]
    simp
  rw [h1]
  unfold exponential
  rw [← subst_mul hs, exp_mul_exp_neg_eq_one, ← coe_substAlgHom hs, map_one]

lemma deriv_exp_neg (L : PowerSeries ℂ) (hL : constantCoeff L = 0) :
    derivative ℂ (exponential (-L)) = - (exponential (-L) * derivative ℂ L) := by
  have hs : HasSubst (-L) := HasSubst.of_constantCoeff_zero' (by simp [hL])
  unfold exponential
  rw [derivative_subst hs, derivative_exp]
  simp

lemma coeff_X_mul_deriv (F : PowerSeries ℂ) (n : ℕ) :
    coeff n (X * derivative ℂ F) = n * coeff n F := by
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

lemma coeff_succ_eq (a b : ℂ) (F : PowerSeries ℂ) (n : ℕ) :
    coeff (n + 1) (F + C a * X * F + C b * X ^ 2 * derivative ℂ F) =
      coeff (n + 1) F + (a + b * n) * coeff n F := by
  have h : F + C a * X * F + C b * X ^ 2 * derivative ℂ F =
      F + C a * (X * F) + C b * (X * (X * derivative ℂ F)) := by ring
  rw [h]
  simp only [map_add, coeff_C_mul, coeff_succ_X_mul, coeff_X_mul_deriv]
  ring

lemma coeff_zero_eq (a b : ℂ) (F : PowerSeries ℂ) :
    coeff 0 (F + C a * X * F + C b * X ^ 2 * derivative ℂ F) = coeff 0 F := by
  have h : F + C a * X * F + C b * X ^ 2 * derivative ℂ F =
      F + C a * (X * F) + C b * (X * (X * derivative ℂ F)) := by ring
  rw [h]
  simp only [map_add, coeff_C_mul, coeff_zero_X_mul]
  ring

lemma main_aux (a b : ℂ) (L : PowerSeries ℂ) (hL : constantCoeff L = 0) :
    (exponential L = 1 + C a * X - C b * X ^ 2 * derivative ℂ L ↔
      ∀ n : ℕ, coeff n (exponential (-L)) =
        (-1 : ℂ) ^ n * ∏ m ∈ Finset.range n, (a + b * (m : ℂ))) := by
  have hEF := exp_mul_exp_neg L hL
  have hF' := deriv_exp_neg L hL
  generalize exponential L = E at hEF
  generalize exponential (-L) = F at hEF hF'
  have key : (E = 1 + C a * X - C b * X ^ 2 * derivative ℂ L) ↔
      (F + C a * X * F + C b * X ^ 2 * derivative ℂ F = 1) := by
    rw [hF']
    constructor
    · intro h
      have h2 : (1 + C a * X - C b * X ^ 2 * derivative ℂ L) * F = 1 := by
        rw [← h]; exact hEF
      linear_combination h2
    · intro h
      have h2 : (1 + C a * X - C b * X ^ 2 * derivative ℂ L) * F = 1 := by
        linear_combination h
      calc E = E * ((1 + C a * X - C b * X ^ 2 * derivative ℂ L) * F) := by
              rw [h2, mul_one]
        _ = (1 + C a * X - C b * X ^ 2 * derivative ℂ L) * (E * F) := by ring
        _ = _ := by rw [hEF, mul_one]
  rw [key]
  have h3 : ∀ n : ℕ, coeff (n + 1) (1 : PowerSeries ℂ) = 0 := by
    intro n
    simp [coeff_one]
  constructor
  · intro h n
    induction n with
    | zero =>
      have h0 := congrArg (coeff 0) h
      rw [coeff_zero_eq] at h0
      simpa using h0
    | succ n ih =>
      have h1 := congrArg (coeff (n + 1)) h
      rw [coeff_succ_eq, h3, ih] at h1
      rw [Finset.prod_range_succ, pow_succ]
      linear_combination h1
  · intro h
    ext n
    cases n with
    | zero =>
      rw [coeff_zero_eq, h 0]
      simp
    | succ n =>
      rw [coeff_succ_eq, h (n + 1), h n, Finset.prod_range_succ, pow_succ, h3]
      ring

end OMAaux2112

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11672.main := by
  intro a b L hL
  exact OMAaux2112.main_aux a b L hL
