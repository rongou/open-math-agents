import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3_H3_R2
import Mathlib
-- READY step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R3.H3.R2.H2 | PR 95279 | by LB3 (claude-code, claude-opus-5-5)
namespace LB3v2
theorem H2 : ∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e → 2 ≤ (1 + p ^ e).factorization 2 := by
  rintro p e - - h3 ⟨j, rfl⟩
  have hm : p ^ (2 * j + 1) % 4 = 3 := by
    have h9 : p ^ 2 % 4 = 1 := by simp [Nat.pow_mod, h3]
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h9, h3]
    norm_num
  have hd : 2 ^ 2 ∣ 1 + p ^ (2 * j + 1) := by
    rw [Nat.dvd_iff_mod_eq_zero]; omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd
end LB3v2
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3_H3_R2.H2 := LB3v2.H2