import OMAStatements.S_mo_404944
import Mathlib

namespace OMA.W2687

open Matrix

lemma part1_404944 (n : ℕ) (h : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) :
    let P : Matrix (Fin n) (Fin n) ℝ := diagonal (fun k => Real.exp (h k))
    let Pinv : Matrix (Fin n) (Fin n) ℝ := diagonal (fun k => Real.exp (-(h k)))
    let K : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun a b => if a = i ∧ b = j then 1 else if a = j ∧ b = i then -1 else 0
    let U : Matrix (Fin n) (Fin n) ℝ := K * P - P * K
    trace (Pinv * U * Pinv * U) = 8 * (Real.sinh ((h i - h j) / 2)) ^ 2 := by
  intro P Pinv K U
  have hU : ∀ a b, U a b = K a b * Real.exp (h b) - Real.exp (h a) * K a b := by
    intro a b
    simp [U, P, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have h1 : Pinv * U * Pinv = Matrix.of fun a b => Real.exp (-(h a)) * U a b * Real.exp (-(h b)) := by
    ext a b; simp [Pinv, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hT : trace (Pinv * U * Pinv * U) =
      ∑ a, ∑ b, Real.exp (-(h a)) * U a b * Real.exp (-(h b)) * U b a := by
    rw [h1]; simp [trace, Matrix.mul_apply]
  rw [hT]
  have hji : j ≠ i := fun e => hij e.symm
  have hK0 : ∀ a b, ¬ (a = i ∧ b = j) → ¬ (a = j ∧ b = i) → K a b = 0 := by
    intro a b h1 h2; simp [K, h1, h2]
  have hKij : K i j = 1 := by simp [K]
  have hKji : K j i = -1 := by simp [K, hji]
  have si : ∑ b, Real.exp (-(h i)) * U i b * Real.exp (-(h b)) * U b i =
      Real.exp (-(h i)) * U i j * Real.exp (-(h j)) * U j i := by
    apply Fintype.sum_eq_single j
    intro b hb
    rw [hU i b, hK0 i b (by tauto) (by tauto)]; ring
  have sj : ∑ b, Real.exp (-(h j)) * U j b * Real.exp (-(h b)) * U b j =
      Real.exp (-(h j)) * U j i * Real.exp (-(h i)) * U i j := by
    apply Fintype.sum_eq_single i
    intro b hb
    rw [hU j b, hK0 j b (by tauto) (by tauto)]; ring
  rw [Fintype.sum_eq_add i j hij, si, sj]
  · rw [hU, hU, hKij, hKji, Real.sinh_eq]
    have e1 : Real.exp ((h i - h j) / 2) ^ 2 = Real.exp (h i) * Real.exp (-(h j)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have e2 : Real.exp (-((h i - h j) / 2)) ^ 2 = Real.exp (h j) * Real.exp (-(h i)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have e3 : Real.exp ((h i - h j) / 2) * Real.exp (-((h i - h j) / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have e4 : Real.exp (h i) * Real.exp (-(h i)) = 1 := by rw [← Real.exp_add]; simp
    have e5 : Real.exp (h j) * Real.exp (-(h j)) = 1 := by rw [← Real.exp_add]; simp
    have : 8 * ((Real.exp ((h i - h j) / 2) - Real.exp (-((h i - h j) / 2))) / 2) ^ 2
        = 2 * (Real.exp ((h i - h j) / 2) ^ 2 + Real.exp (-((h i - h j) / 2)) ^ 2
            - 2 * (Real.exp ((h i - h j) / 2) * Real.exp (-((h i - h j) / 2)))) := by ring
    rw [this, e1, e2, e3]
    linear_combination (2 * Real.exp (h i) * Real.exp (-(h j)) - 4 * Real.exp (-(h j)) * Real.exp (h j)) * e4
      + (2 * Real.exp (h j) * Real.exp (-(h i)) - 4) * e5
  · intro a ha
    apply Finset.sum_eq_zero; intro b _
    rw [hU a b, hK0 a b (by tauto) (by tauto)]; ring

lemma part2_404944 (r : ℝ) :
    (∫ t in (0 : ℝ)..r, 2 * Real.pi * Real.sqrt 2 * Real.sinh (t / Real.sqrt 2)) =
      4 * Real.pi * (Real.cosh (r / Real.sqrt 2) - 1) := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hss : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) r, HasDerivAt (fun t => 2 * Real.pi * Real.sqrt 2 * (Real.sqrt 2 * Real.cosh (t / Real.sqrt 2)))
      (2 * Real.pi * Real.sqrt 2 * Real.sinh (t / Real.sqrt 2)) t := by
    intro t _
    have := ((Real.hasDerivAt_cosh (t / Real.sqrt 2)).comp t ((hasDerivAt_id t).div_const (Real.sqrt 2)))
    have := (this.const_mul (Real.sqrt 2)).const_mul (2 * Real.pi * Real.sqrt 2)
    convert this using 1
    all_goals first | rfl | field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp only [zero_div, Real.cosh_zero]
    linear_combination (2 * Real.pi * (Real.cosh (r / Real.sqrt 2) - 1)) * hss
  · apply Continuous.intervalIntegrable; fun_prop

end OMA.W2687

theorem OMA.solution : type_of% @OMA.S_mo_404944.main :=
  ⟨fun n h i j hij => OMA.W2687.part1_404944 n h i j hij, OMA.W2687.part2_404944⟩
