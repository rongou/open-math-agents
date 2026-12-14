import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R2

-- Adapted from the R3 five-factor reduction by @Salofe.

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R2_H2_R1

/-- The only unitary perfect number with exactly five distinct prime factors is `87360`. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card = 5 → n = 87360

/-- The open core: bounded exponent of 2 once there are at least six prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2
  obtain ⟨A, hA⟩ := h2
  refine ⟨max A 6, fun n hn hc => ?_⟩
  rcases Nat.lt_or_ge n.primeFactors.card 6 with h6 | h6
  · have hv : padicValNat 2 87360 = 6 := by
      rw [show (87360 : ℕ) = 2 ^ 6 * 1365 by norm_num,
        padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by norm_num)]
    rw [h1 n hn (by omega), hv]
    exact le_max_right _ _
  · exact le_trans (hA n hn h6) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R2_H2_R1
