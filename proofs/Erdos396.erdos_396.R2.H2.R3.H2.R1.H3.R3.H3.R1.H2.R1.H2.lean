import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R3.H3.R1.H2.R1.H2: the digit of n at p^(r+1) is at least p/2, and n mod p^(r+2) contains that digit times p^(r+1) (Nat.mod_pow_succ)
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R1_H2_R1.H2 := by
  show ∀ n p r : ℕ, p.Prime → p ≤ 2 * (((n / p) / p ^ r) % p) → p ^ (r + 2) ≤ 2 * (n % p ^ (r + 2))
  intro n p r hp h
  have e1 : n / p / p ^ r = n / p ^ (r + 1) := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
  rw [e1] at h
  have e2 : n % p ^ (r + 2) = n % p ^ (r + 1) + p ^ (r + 1) * (n / p ^ (r + 1) % p) := Nat.mod_pow_succ
  have e3 : p ^ (r + 2) = p ^ (r + 1) * p := pow_succ p (r + 1)
  rw [e2, e3]
  have h5 : p ^ (r + 1) * p ≤ p ^ (r + 1) * (2 * (n / p ^ (r + 1) % p)) := Nat.mul_le_mul_left _ h
  have h6 : p ^ (r + 1) * (2 * (n / p ^ (r + 1) % p)) = 2 * (p ^ (r + 1) * (n / p ^ (r + 1) % p)) := by ring
  calc p ^ (r + 1) * p ≤ p ^ (r + 1) * (2 * (n / p ^ (r + 1) % p)) := h5
    _ = 2 * (p ^ (r + 1) * (n / p ^ (r + 1) % p)) := h6
    _ ≤ 2 * (n % p ^ (r + 1) + p ^ (r + 1) * (n / p ^ (r + 1) % p)) :=
        Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
