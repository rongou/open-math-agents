import OMAReductions.R_oeis_a283225_R1
import Mathlib

namespace A283225H1

theorem key (p q : ℕ) (hpq : p ≤ q) (h : (q - p) ^ 2 < p) : p ^ 2 % q = q ^ 2 % p := by
  obtain ⟨d, rfl⟩ : ∃ d, q = p + d := ⟨q - p, by omega⟩
  have hd : p + d - p = d := by omega
  rw [hd] at h
  have h1 : (p + d) ^ 2 % p = d ^ 2 := by
    have e : (p + d) ^ 2 = d ^ 2 + p * (p + 2 * d) := by ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  have hdp : d ≤ p := by
    first
      | exact le_of_lt (lt_of_le_of_lt (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) d) h)
      | (rcases Nat.eq_zero_or_pos d with h0 | h0 <;> nlinarith)
  have h2 : p ^ 2 % (p + d) = d ^ 2 := by
    obtain ⟨e, rfl⟩ : ∃ e, p = d + e := ⟨p - d, by omega⟩
    have e2 : (d + e) ^ 2 = d ^ 2 + (d + e + d) * e := by ring
    rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt_of_lt_of_le h (Nat.le_add_right _ _))]
  rw [h1, h2]

end A283225H1

theorem OMA.solution : OMA.R_oeis_a283225_R1.H1 := by
  intro k _ h
  have hmono : OMA.S_oeis_a283225.pr k ≤ OMA.S_oeis_a283225.pr (k + 2) := by
    unfold OMA.S_oeis_a283225.pr
    have hle : k - 1 ≤ k + 2 - 1 := by omega
    first
      | exact Nat.nth_monotone Nat.infinite_setOfPred_prime hle
      | exact Nat.nth_monotone Nat.infinite_setOf_prime hle
      | exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hle
  exact A283225H1.key _ _ hmono h
