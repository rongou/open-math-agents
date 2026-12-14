import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H1.R2
-- Credit: @dogaozden

open EuclideanGeometry
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R2.H1
  intro p e hp hp2 h
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h4 : p ^ e % 4 = 1 := by
    rcases h with ⟨s, rfl⟩ | h1
    · have hp2' : p ^ 2 % 4 = 1 := by
        rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h <;>
          (rw [Nat.pow_mod, h]) <;> norm_num
      (rw [← two_mul, pow_mul, Nat.pow_mod, hp2', one_pow]) <;> norm_num
    · (rw [Nat.pow_mod, h1, one_pow]) <;> norm_num
  have hm : 1 + p ^ e = 2 * ((1 + p ^ e) / 2) := by omega
  have hmo : ¬ 2 ∣ (1 + p ^ e) / 2 := by omega
  rw [hm, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hmo]
