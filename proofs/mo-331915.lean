import OMAStatements.S_mo_331915
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_331915.main := by
  intro n k _ _
  have hM (m : ℕ) : ∫ x in (0 : ℝ)..1, x ^ m * Real.log x = -1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
    let d : ℝ := ((m + 1 : ℕ) : ℝ)
    have hd : d ≠ 0 := by positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun x => x ^ (m + 1) * (Real.log x / d - 1 / d ^ 2)) zero_le_one]
    · simp [d, neg_div]
    · have hEq : (fun x : ℝ => x ^ (m + 1) * (Real.log x / d - 1 / d ^ 2)) =
          fun x => x ^ m * (x * Real.log x) / d - x ^ (m + 1) / d ^ 2 := by
        ext x; rw [pow_succ]; ring
      rw [hEq]
      exact ((((continuous_pow m).mul Real.continuous_mul_log).div_const d).sub
        ((continuous_pow (m + 1)).div_const _)).continuousOn
    · intro x hx
      have hx0 : x ≠ 0 := hx.1.ne'
      refine ((hasDerivAt_pow (m + 1) x).mul
        (((Real.hasDerivAt_log hx0).div_const d).sub_const _)).congr_deriv ?_
      simp only [pow_succ, Nat.add_sub_cancel]; field_simp [hx0, hd]; dsimp [d]; ring
    · exact intervalIntegral.intervalIntegrable_log'.continuousOn_mul (continuous_pow m).continuousOn
  have hInt (m : ℕ) (c : ℝ) :
      IntervalIntegrable (fun x => c * (x ^ m * Real.log x)) MeasureTheory.volume 0 1 :=
    (intervalIntegral.intervalIntegrable_log'.continuousOn_mul (continuous_pow m).continuousOn).const_mul c
  have hE (x : ℝ) :
      Polynomial.aeval x (Polynomial.shiftedLegendre n) * x ^ n * (1 - x) ^ k * Real.log x =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
          ((-1 : ℝ) ^ i * n.choose i * (n + i).choose n * ((-1 : ℝ) ^ j * k.choose j)) *
            (x ^ (n + i + j) * Real.log x) := by
    rw [Polynomial.shiftedLegendre, ← neg_add_eq_sub, add_pow]
    simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast, Polynomial.aeval_X,
      one_pow, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [neg_pow, pow_add, pow_add]; ring
  simp_rw [hE]
  rw [intervalIntegral.integral_finsetSum fun i _ => by
    rw [show (fun x => ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ i * n.choose i * (n + i).choose n * ((-1 : ℝ) ^ j * k.choose j)) *
          (x ^ (n + i + j) * Real.log x)) =
      ∑ j ∈ Finset.range (k + 1), fun x =>
        ((-1 : ℝ) ^ i * n.choose i * (n + i).choose n * ((-1 : ℝ) ^ j * k.choose j)) *
          (x ^ (n + i + j) * Real.log x) by funext x; simp]
    exact IntervalIntegrable.sum _ fun j _ => hInt _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => hInt _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, hM]
