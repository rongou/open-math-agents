import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H2_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R9.H1.R3.H2.R2.H1.R1.H2: a Mersenne prime in S divides 2^a + 1 (so it is 3), or C, or 1 + p for a non-Mersenne p in S
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H2_R2_H1_R1.H2 := by
  intro C D B a hC S hS hB heq q hq
  obtain ⟨hqp, hq2⟩ := hS q hq
  by_cases hmers : ∀ m : ℕ, q + 1 ≠ 2 ^ m
  · have hqB := hB q hq hmers
    exact le_trans (by omega) (le_trans (le_max_right C (B + 1)) (le_max_right 3 _))
  · push_neg at hmers
    obtain ⟨m, hm⟩ := hmers
    have hdvd : q ∣ (2 ^ a + 1) * C * (∏ p ∈ S, (1 + p)) := by
      rw [heq]
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun p => p) hq) _
    rcases (Nat.Prime.dvd_mul hqp).mp hdvd with h | h
    · rcases (Nat.Prime.dvd_mul hqp).mp h with h | h
      · have hq3 : q ≤ 3 := by
          by_contra hgt
          have hm3 : 3 ≤ m := by
            by_contra hm3
            have h4 : 2 ^ m ≤ 4 := by
              calc 2 ^ m ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
                _ = 4 := by norm_num
            omega
          have hmod : 2 ^ m ≡ 1 [MOD q] := by
            rw [← hm]
            exact Nat.add_mod_left q 1
          have hsplit : 2 ^ a ≡ 2 ^ (a % m) [MOD q] := by
            conv_lhs => rw [← Nat.div_add_mod a m]
            rw [pow_add, pow_mul]
            have h1 : (2 ^ m) ^ (a / m) ≡ 1 [MOD q] := by
              have h0 := hmod.pow (a / m)
              rwa [one_pow] at h0
            have h5 := h1.mul_right (2 ^ (a % m))
            rwa [one_mul] at h5
          have hdr : q ∣ 2 ^ (a % m) + 1 := by
            have h2 : 2 ^ a + 1 ≡ 2 ^ (a % m) + 1 [MOD q] := hsplit.add_right 1
            exact Nat.modEq_zero_iff_dvd.mp (h2.symm.trans (Nat.modEq_zero_iff_dvd.mpr h))
          have hr : a % m < m := Nat.mod_lt a (by omega)
          have hle : 2 ^ (a % m) ≤ 2 ^ (m - 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have hpw : 2 ^ m = 2 * 2 ^ (m - 1) := by
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            rw [Nat.add_sub_cancel]
            ring
          have h4 : 4 ≤ 2 ^ (m - 1) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h6 := Nat.le_of_dvd (by positivity) hdr
          omega
        exact le_trans hq3 (le_max_left 3 _)
      · have hqC := Nat.le_of_dvd hC h
        exact le_trans hqC (le_trans (le_max_left C (B + 1)) (le_max_right 3 _))
    · obtain ⟨p, hp, hqp1⟩ := (Prime.dvd_finset_prod_iff hqp.prime _).mp h
      by_cases hpm : ∀ m' : ℕ, p + 1 ≠ 2 ^ m'
      · have hpB := hB p hp hpm
        have hle := Nat.le_of_dvd (by omega) hqp1
        exact le_trans (by omega) (le_trans (le_max_right C (B + 1)) (le_max_right 3 _))
      · push_neg at hpm
        obtain ⟨m', hm'⟩ := hpm
        exfalso
        have h1 : q ∣ 2 ^ m' := by
          rw [← hm', add_comm]
          exact hqp1
        have h2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h1)
        omega
