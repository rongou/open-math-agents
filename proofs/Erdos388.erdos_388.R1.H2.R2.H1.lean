import OMAReductions.R_Erdos388_erdos_388_R1_H2_R2
import Mathlib.Data.Nat.Choose.Factorization

-- Credit: @FransDevelopment
/-! Shorter proof following the existing factorial argument and reduction #147499.
Compare valuations directly using the factorial of the largest even integer at most k-l. -/
open Nat

theorem OMA.solution : OMA.R_Erdos388_erdos_388_R1_H2_R2.H1 := by
  intro m k x l hl h e
  let t := (k-l)/2
  have d : (2*t).factorial ∣ (x+l).choose l := by
    rw [(EqualBlocks.block_eq_iff_binomial h).mp e]
    exact dvd_mul_of_dvd_left ((factorial_dvd_factorial (Nat.mul_div_le (k-l) 2)).trans
      (factorial_dvd_ascFactorial (l+1) (k-l))) _
  have v := (factorization_le_iff_dvd (factorial_ne_zero _)
    (choose_pos (show l ≤ x+l by omega)).ne').mpr d 2
  rw [factorization_factorial_mul prime_two] at v
  exact (Nat.pow_le_pow_right prime_two.pos ((Nat.le_add_left t _).trans v)).trans
    (pow_factorization_choose_le (by omega))
