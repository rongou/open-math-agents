import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R2_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R2_H3_R1.H1 := by
  intro p q e hp hq hp2 hq2 _ hd
  haveI := Fact.mk hp
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hd' : (1 : ZMod p) + (q : ZMod p) ^ (e % (p - 1)) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (1 + q ^ (e % (p - 1))) p).mpr hd
    push_cast at h
    exact h
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro hq0
    rw [hq0] at hd'
    by_cases hk : e % (p - 1) = 0
    · rw [hk, pow_zero, one_add_one_eq_two] at hd'
      have h2 : ((2 : ℕ) : ZMod p) = 0 := by
        push_cast
        exact hd'
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h2)
      omega
    · rw [zero_pow hk, add_zero] at hd'
      exact one_ne_zero hd'
  have hpe : p ∣ 1 + q ^ e := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [← Nat.div_add_mod e (p - 1), pow_add, pow_mul,
      ZMod.pow_card_sub_one_eq_one hq0, one_pow, one_mul]
    exact hd'
  have h2e : 2 ∣ 1 + q ^ e := by
    have hqo : Odd (q ^ e) := (hq.odd_of_ne_two hq2).pow
    exact even_iff_two_dvd.mp (odd_one.add_odd hqo)
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (fun h => hp2 h.symm)
  exact hcop.mul_dvd_of_dvd_of_dvd h2e hpe
