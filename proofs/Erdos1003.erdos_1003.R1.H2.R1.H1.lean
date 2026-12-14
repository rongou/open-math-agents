import OMAReductions.R_Erdos1003_erdos_1003_R1_H2_R1

namespace Erdos1003H1

private theorem pf_5186 : (5186 : ℕ).primeFactors = {2, 2593} := by
  have h5186 : (5186 : ℕ) = 2 * 2593 := by norm_num
  have hp2 : Nat.Prime 2 := by norm_num
  have hp2593 : Nat.Prime 2593 := by norm_num
  rw [h5186, Nat.primeFactors_mul (by norm_num) (by norm_num),
      hp2.primeFactors, hp2593.primeFactors]
  ext x; simp

private theorem pf_5187 : (5187 : ℕ).primeFactors = {3, 7, 13, 19} := by
  have h5187 : (5187 : ℕ) = 3 * (7 * (13 * 19)) := by norm_num
  have hp3 : Nat.Prime 3 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp13 : Nat.Prime 13 := by norm_num
  have hp19 : Nat.Prime 19 := by norm_num
  rw [h5187,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      hp3.primeFactors, hp7.primeFactors, hp13.primeFactors, hp19.primeFactors]
  ext x; simp; tauto

end Erdos1003H1

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R1_H2_R1.H1 := by
  intro N hN
  refine ⟨5186, by omega, by omega, ?_⟩
  rw [Erdos1003H1.pf_5186, show (5186 : ℕ) + 1 = 5187 by norm_num, Erdos1003H1.pf_5187]
  decide
