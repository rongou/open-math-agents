import OMAStatements.S_mo_63593
import Mathlib
open OMA.S_mo_63593 MeasureTheory Matrix Finset
open scoped BigOperators
private theorem a {d n : ℕ} (v : Index d n → ℝ) (x : Fin d → ℝ) :
    poly v x ^ 2 = ∑ i, ∑ j, (v i * v j) * (mon i x * mon j x) := by
  simp only [poly, pow_two, sum_mul, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem OMA.solution : type_of% @OMA.S_mo_63593.main := by
  classical
  intro d n hd Ω ho X hx hs hm C hc
  have b (v : Index d n → ℝ) : (∫ x in Ω, poly v x ^ 2) = ∑ i, ∑ j, (v i * v j) * moment Ω i j := by
    simp_rw [a]
    rw [integral_finsetSum]
    · apply sum_congr rfl; intro i hi
      rw [integral_finsetSum]
      · simp [moment, integral_const_mul]
      · intro j hj; exact (hm i j).const_mul _
    · intro i hi; apply integrable_finsetSum; intro j hj; exact (hm i j).const_mul _
  have c (v : Index d n → ℝ) : (∑ x ∈ X, poly v x ^ 2) / X.card = ∑ i, ∑ j, (v i * v j) * sample X i j := by
    simp_rw [a]
    rw [sum_comm, sum_div]; apply sum_congr rfl; intro i hi
    rw [sum_comm, sum_div]; apply sum_congr rfl; intro j hj
    rw [← mul_sum]; simp only [sample]; ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have d : (C ^ 2 • moment (n := n) Ω - sample X).IsHermitian := by
    apply Matrix.IsHermitian.ext; intro i j; simp [moment, sample, mul_comm]
  rw [and_iff_right d]
  apply forall_congr'; intro v
  have q : star v ⬝ᵥ (C ^ 2 • moment Ω - sample X).mulVec v = C ^ 2 * (∫ x in Ω, poly v x ^ 2) - (∑ x ∈ X, poly v x ^ 2) / X.card := by
    rw [b, c]; simp [dotProduct, mulVec, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [q, sub_nonneg]
  have e : 0 ≤ ∫ x in Ω, poly v x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  nth_rw 1 [← Real.sqrt_sq hc]
  rw [← Real.sqrt_mul (sq_nonneg C), Real.sqrt_le_sqrt_iff (mul_nonneg (sq_nonneg C) e)]
