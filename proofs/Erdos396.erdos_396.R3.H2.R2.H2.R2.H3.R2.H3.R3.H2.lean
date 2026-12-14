import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R2_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R2_H3_R3.H2 := by
  intro n p L hp hn hdvd
  have hp2 := hp.two_le
  have hsub : Finset.Icc 1 L ⊆ ((Finset.Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hjd : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hdvd
    have hle : p ^ j ≤ n + 1 := Nat.le_of_dvd (by omega) hjd
    have hpj : 2 ≤ p ^ j := by
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right (by omega) hj.1
    have hmod : n % p ^ j = p ^ j - 1 := by
      obtain ⟨c, hc⟩ := hjd
      have hc0 : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · rw [h] at hc; omega
        · exact h
      have : n = p ^ j * (c - 1) + (p ^ j - 1) := by
        obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_add] at hc
        omega
      rw [this, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hj.1, ?_⟩, ?_⟩
    · exact Nat.le_log_of_pow_le hp2 (by omega)
    · rw [hmod]; omega
  have := Finset.card_le_card hsub
  simpa using this
