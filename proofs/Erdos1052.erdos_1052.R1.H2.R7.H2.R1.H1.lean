import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R7_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R7_H2_R1.H1 := by
  intro a ha
  by_contra hcon
  push Not at hcon
  have hn0 : 2 ^ a + 1 ≠ 0 := by positivity
  have hodd : ¬ 2 ∣ 2 ^ a + 1 := by
    intro h
    have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have huniq : ∀ {d : ℕ}, Nat.Prime d → d ∣ 2 ^ a + 1 → d = 3 := by
    intro d hd hdvd
    have h3 : d ≤ 3 := by
      by_contra h
      exact hcon d hd (by omega) hdvd
    have h2 : 2 ≤ d := hd.two_le
    interval_cases d
    · exact absurd hdvd hodd
    · rfl
  obtain ⟨k, heq⟩ : ∃ k, 2 ^ a + 1 = 3 ^ k :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn0 huniq⟩
  obtain ⟨c, hc⟩ : 16 ∣ 2 ^ a := by
    have : 2 ^ 4 ∣ 2 ^ a := pow_dvd_pow 2 ha
    simpa using this
  have hmod16 : 3 ^ k % 16 = 1 := by rw [← heq, hc]; omega
  have hk : 3 ^ k = (3 ^ 4) ^ (k / 4) * 3 ^ (k % 4) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have hk16 : 3 ^ k % 16 = 3 ^ (k % 4) % 16 := by
    rw [hk, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hr : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hk4 : k % 4 = 0 := by
    rw [hk16] at hmod16
    generalize k % 4 = t at hmod16 hr ⊢
    interval_cases t <;> first | rfl | (norm_num at hmod16)
  have hmod5 : 3 ^ k % 5 = 1 := by
    rw [hk, hk4, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h5 : 5 ∣ 2 ^ a := by
    have : (2 ^ a + 1) % 5 = 1 := by rw [heq]; exact hmod5
    omega
  have := (Nat.prime_five.dvd_of_dvd_pow h5)
  omega
