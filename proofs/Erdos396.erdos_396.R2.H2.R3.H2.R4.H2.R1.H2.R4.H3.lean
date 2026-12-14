import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R4

/-! # Proof of `Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R4.H2.R3.H3` -/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R4.H3 := by
  intro p q hp hcb
  have hpos : 0 < q.centralBinom.factorization p :=
    hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero q) hcb
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (q + q)))] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  rw [mem_filter, mem_Ico] at hj
  have hq_pos : 0 < p ^ j := pow_pos hp.pos j
  have hdm := Nat.div_add_mod q (p ^ j)
  have h1 : (2 * (q / p ^ j) + 1) * p ^ j ≤ 2 * q := by grind
  exact ⟨j, hj.1.1, Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hq_pos).mpr h1)⟩
