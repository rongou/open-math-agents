import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R4.H3.R1.H2.R2.H2.R1.H1: Legendre digit-sum formula for the central binomial coefficient
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2_H2_R1.H1 := by
  intro p m hp
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp]
  have h1 := sub_one_mul_padicValNat_factorial (p := p) m
  have h2 := sub_one_mul_padicValNat_factorial (p := p) (2 * m)
  have d1 := Nat.digit_sum_le p m
  have d2 := Nat.digit_sum_le p (2 * m)
  have hc : padicValNat p (Nat.centralBinom m) + 2 * padicValNat p (m.factorial) =
      padicValNat p ((2 * m).factorial) := by
    have e : Nat.centralBinom m * (m.factorial * m.factorial) = (2 * m).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
      have h2m : 2 * m - m = m := by omega
      rw [h2m] at h
      rw [Nat.centralBinom_eq_two_mul_choose, ← h]; ring
    rw [← e, padicValNat.mul (Nat.centralBinom_ne_zero m) (by positivity),
      padicValNat.mul (by positivity) (by positivity)]
    ring
  have key : (p - 1) * padicValNat p (Nat.centralBinom m) +
      2 * ((p - 1) * padicValNat p (m.factorial)) = (p - 1) * padicValNat p ((2 * m).factorial) := by
    rw [← hc]; ring
  omega
