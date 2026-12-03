-- retrigger check-proof yet again
-- retrigger check-proof once more
-- retrigger check-proof again
-- retrigger check-proof
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H2_R3

private theorem pow_mod_two_odd {p k : ℕ} (h : p % 3 = 2) : p ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hk : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by omega
    have hsq : p ^ 2 % 3 = 1 := by rw [pow_two, Nat.mul_mod, h]
    rw [hk, pow_add, Nat.mul_mod, ih, hsq]

private theorem pow_mod_one {p e : ℕ} (h : p % 3 = 1) : p ^ e % 3 = 1 := by
  induction e with
  | zero => rfl
  | succ e ih => rw [pow_succ, Nat.mul_mod, ih, h]

private theorem pow_mod_two_even {p k : ℕ} (h : p % 3 = 2) : p ^ (k + k) % 3 = 1 := by
  have hsq : p ^ 2 % 3 = 1 := by rw [pow_two, Nat.mul_mod, h]
  have hk : k + k = 2 * k := by omega
  rw [hk, pow_mul]
  exact pow_mod_one hsq

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H2_R3.H1 := by
  intro p e
  refine ⟨?_, ?_⟩
  · intro h
    rcases h with ⟨hp, hodd⟩
    obtain ⟨k, rfl⟩ := hodd
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, pow_mod_two_odd hp]
  · intro h hdiv
    rw [Nat.dvd_iff_mod_eq_zero] at hdiv
    rcases h with hp | ⟨hp, heven⟩
    · have hpow : p ^ e % 3 = 1 := pow_mod_one hp
      rw [Nat.add_mod, hpow] at hdiv
      revert hdiv
      decide
    · obtain ⟨k, rfl⟩ := heven
      have hpow : p ^ (k + k) % 3 = 1 := pow_mod_two_even hp
      rw [Nat.add_mod, hpow] at hdiv
      revert hdiv
      decide
