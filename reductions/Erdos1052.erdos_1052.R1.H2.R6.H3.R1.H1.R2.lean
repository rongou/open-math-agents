import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R6.H3.R1.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R6.H3.R1.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H1_R2

-- The primitive divisor theorem at exponent 2 * b supplies a prime of order
-- 2 * b for b > 3. Such a prime divides the plus factor and exceeds b.
def H1 : Prop :=
  ∀ b : ℕ, 3 < b → ∃ p ∈ (2 ^ b + 1).primeFactors, b < p

-- Bound only the large prime factors of the plus factors realized in a tower.
def H2 : Prop :=
  ∃ P : ℕ, ∀ b q e n p : ℕ, q ∈ (2 ^ b + 1).primeFactors → ¬ q ∣ b →
    Erdos1052.IsUnitaryPerfect n → padicValNat 2 n = q ^ (e + 1) * b →
    p ∈ (2 ^ b + 1).primeFactors → b < p → p ≤ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1.H1 := by
  rintro hlarge ⟨P, hP⟩
  refine ⟨max 3 P, ?_⟩
  intro b q e n hq hfree hn he
  by_cases hb : b ≤ 3
  · exact hb.trans (le_max_left _ _)
  · obtain ⟨p, hp, hbp⟩ := hlarge b (by omega)
    exact hbp.le.trans ((hP b q e n p hq hfree hn he hp hbp).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H1_R2
