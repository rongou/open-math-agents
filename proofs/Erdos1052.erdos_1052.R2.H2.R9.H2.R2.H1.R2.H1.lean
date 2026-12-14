import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R2_H1_R2
import Mathlib

namespace Go1

lemma two_pow_even_mod3 (m : ℕ) : 2 ^ (2 * m) % 3 = 1 := by
  rw [pow_mul]
  norm_num [Nat.pow_mod]

lemma core (p : ℕ) (hp : p.Prime) (h3 : p % 3 = 1) (k : ℕ) (hk : 2 ^ k = 1 + p)
    (a : ℕ) : ¬ p ∣ 2 ^ a + 1 := by
  intro hdiv
  have hodd : Odd k := by
    rcases Nat.even_or_odd' k with ⟨m, hm | hm⟩
    · exfalso
      have := two_pow_even_mod3 m
      rw [← hm, hk] at this
      omega
    · exact ⟨m, hm⟩
  have h1 : 2 ^ a + 1 ∣ (2 ^ a) ^ k + 1 ^ k := Odd.nat_add_dvd_pow_add_pow _ _ hodd
  have h2 : 2 ^ k - 1 ∣ (2 ^ k) ^ a - 1 ^ a := Nat.sub_dvd_pow_sub_pow (2 ^ k) 1 a
  have hpk : 2 ^ k - 1 = p := by omega
  rw [hpk] at h2
  have h1' : p ∣ (2 ^ a) ^ k + 1 ^ k := hdiv.trans h1
  have e : (2 ^ k) ^ a = (2 ^ a) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [e] at h2
  simp only [one_pow] at h1' h2
  have hpos : 1 ≤ (2 ^ a) ^ k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h3' : p ∣ ((2 ^ a) ^ k + 1) - ((2 ^ a) ^ k - 1) := Nat.dvd_sub h1' h2
  have e2 : ((2 ^ a) ^ k + 1) - ((2 ^ a) ^ k - 1) = 2 := by omega
  rw [e2] at h3'
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h3'
  have hge : 2 ≤ p := hp.two_le
  have : p = 2 := le_antisymm hle hge
  rw [this] at h3
  omega

end Go1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R2_H1_R2.H1 := by
  intro p hp h3 hord a
  have hmul := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  rw [hord, mul_one] at hmul
  exact Go1.core p hp h3 _ hmul a
