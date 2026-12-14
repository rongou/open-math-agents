import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R1.H2.R2.H2.R1.H2: write n = p*q + i with i < p, so both (n-i)/p and n/p equal q, then n/p/p^r = n/p^(r+1)
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  show ∀ n i p r : ℕ, 0 < p → i < p → i ≤ n → p ∣ n - i → ((n - i) / p) / p ^ r = n / p ^ (r + 1)
  intro n i p r hp hi hin hdvd
  obtain ⟨q, hq⟩ := hdvd
  have hn : n = p * q + i := by omega
  have h1 : (n - i) / p = q := by
    rw [hq]
    exact Nat.mul_div_cancel_left q hp
  have h2 : (p * q + i) / p = q := by
    rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hi, Nat.add_zero]
  have h3 : n / p ^ (r + 1) = n / p / p ^ r := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
  rw [h1, h3, hn, h2]
