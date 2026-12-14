import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H1_R1.H2 := by
  intro p e hp hp2 hcond
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
  have hmod1 : p ^ e % 4 = 1 := by
    rcases hcond with ⟨k, rfl⟩ | hp4
    · have hsq : p ^ 2 % 4 = 1 := by
        rw [Nat.pow_mod]
        have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases hp4 with h | h <;> rw [h]
      rw [← two_mul, pow_mul, Nat.pow_mod, hsq]
      simp
    · rw [Nat.pow_mod, hp4]; simp
  have hne0 : 1 + p ^ e ≠ 0 := by positivity
  have hdvd2 : 2 ∣ 1 + p ^ e := by omega
  have hndvd4 : ¬ 2 ^ 2 ∣ 1 + p ^ e := by omega
  have hge1 : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hne0).mp hdvd2
  have hlt2 : ¬ 2 ≤ (1 + p ^ e).factorization 2 :=
    fun h2 => hndvd4 ((Nat.prime_two.pow_dvd_iff_le_factorization hne0).mpr h2)
  omega
