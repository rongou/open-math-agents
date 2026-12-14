import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H3_R2
import Mathlib

-- READY step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R3.H3.R2.H3 | PR 94899 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3v2

theorem H3 : ∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1) := by
  intro a ha
  have he : Even (2 ^ a) := (Nat.even_pow' (by omega)).mpr even_two
  refine ⟨Nat.factorization_eq_zero_of_not_dvd ?_, he.add_one⟩
  rw [add_comm, ← even_iff_two_dvd]
  exact Nat.not_even_iff_odd.mpr he.add_one

end LB3v2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H3_R2.H3 := LB3v2.H3
