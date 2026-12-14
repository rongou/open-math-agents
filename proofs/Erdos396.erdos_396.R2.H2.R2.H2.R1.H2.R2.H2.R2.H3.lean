import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R2
import Mathlib

-- Credit (first proof): @mattdorman
-- p^j divides n % p^j + 1, so n % p^j = p^j - 1 and p^j >= 2.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R2.H3 := by
  intro n p L hp _ h j hj
  simp only [Finset.mem_Icc] at hj
  have := hp.two_le.trans (Nat.le_self_pow (by omega : j ≠ 0) p)
  have d : p ^ j ∣ n % p ^ j + 1 := (Nat.dvd_add_right (dvd_mul_right _ (n / p ^ j))).1
    (by rw [← add_assoc, Nat.div_add_mod]; exact (pow_dvd_pow p hj.2).trans h)
  have := Nat.le_of_dvd (Nat.succ_pos _) d
  omega
