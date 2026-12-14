import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2_H2_R1_H1_R2
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R1.H2.R2.H2.R1.H1.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R1.H2.R2.H2.R1.H1.R2
-- Credit: @muhuuh
-- Kummer: the exponent of p in centralBinom n = choose (n + n) n counts the j ≥ 1 with
-- p^j ≤ n % p^j + n % p^j (Mathlib's Nat.factorization_choose'). If p divides it the count is
-- positive, so some j ≥ 1 has p^j ≤ 2 · (n % p^j).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2_H2_R1_H1_R2.H1 := by
  intro p n hp hd
  have hne : Nat.centralBinom n ≠ 0 := (Nat.centralBinom_pos n).ne'
  have h1 := (hp.dvd_iff_one_le_factorization hne).mp hd
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self _)] at h1
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h1
  rw [Finset.mem_filter, Finset.mem_Ico] at hi
  exact ⟨i, hi.1.1, by rw [two_mul]; exact hi.2⟩
