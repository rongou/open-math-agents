import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2_H3_R3.H2 := by
  intro n p L hp hn hdvd
  have hp2 := hp.two_le
  have key : ∀ j, 1 ≤ j → j ≤ L → 1 ≤ (2 * n) / p ^ j - 2 * (n / p ^ j) := by
    intro j hj1 hjL
    have hq : 2 ≤ p ^ j := by
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
    have hd : p ^ j ∣ n + 1 := (pow_dvd_pow p hjL).trans hdvd
    obtain ⟨c, hc⟩ := hd
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
    generalize p ^ j = q at hq hc
    have e1 : n / q = d := by
      apply Nat.div_eq_of_lt_le
      · nlinarith
      · nlinarith
    have e2 : (2 * n) / q = 2 * d + 1 := by
      apply Nat.div_eq_of_lt_le
      · nlinarith
      · nlinarith
    rw [e1, e2]
    omega
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  have hpl : p ^ L ≤ n + 1 := by
    rw [hm]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm0)
  have hLlt : L < p ^ L := Nat.lt_pow_self hp2
  have hsub : Finset.Ico 1 (L + 1) ⊆ Finset.Ico 1 (2 * n + 1) := by
    intro j hj
    simp only [Finset.mem_Ico] at hj ⊢
    omega
  calc L = ∑ j ∈ Finset.Ico 1 (L + 1), 1 := by simp
    _ ≤ ∑ j ∈ Finset.Ico 1 (L + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
        apply Finset.sum_le_sum
        intro j hj
        simp only [Finset.mem_Ico] at hj
        exact key j hj.1 (by omega)
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub
