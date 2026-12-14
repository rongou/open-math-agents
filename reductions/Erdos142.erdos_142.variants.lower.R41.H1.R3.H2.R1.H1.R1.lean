import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R3_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R3_H2_R1_H1_R1

open Real
open scoped Pointwise

/-- Polynomial BSG in sumset form. The fourth-power difference bound
and the cubic sum-difference inequality give the twelfth power here. -/
def H1 : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ (A : Finset ℕ) (K : ℝ), 1 ≤ K →
    (A.card : ℝ) ^ 3 ≤ K * (Finset.addEnergy A A : ℝ) →
    ∃ B ⊆ A, (A.card : ℝ) ≤ D * K * B.card ∧
      ((B + B).card : ℝ) ≤ (B.card : ℝ) * (D * K ^ 12)

/-- Numerical absorption of the polynomial extraction losses. -/
def H2 : Prop :=
  ∀ (M : ℕ) (D : ℝ), 1 ≤ D → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (e : ℝ), e ≤ (n : ℝ) ^ 3 →
      C * (n : ℝ) ^ 3 < e * log (n : ℝ) ^ 3 →
      ∃ K : ℝ, 1 ≤ K ∧ (n : ℝ) ^ 3 ≤ K * e ∧
        ∀ b : ℕ, (n : ℝ) ≤ D * K * b →
          M ≤ b ∧ D * K ^ 12 ≤ log (b : ℝ) ^ 40

/-- Three entries determine the fourth in an additive quadruple. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, (Finset.addEnergy A A : ℝ) ≤ (A.card : ℝ) ^ 3

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R3_H2_R1.H1 := by
  rintro ⟨D, hD, extract⟩ absorb bound M
  obtain ⟨C, hC, h⟩ := absorb M D hD
  refine ⟨C, hC, fun A hA => ?_⟩
  obtain ⟨K, hK, he, hb⟩ := h A.card (Finset.addEnergy A A) (bound A) hA
  obtain ⟨B, hBA, hsize, hsum⟩ := extract A K hK he
  obtain ⟨hM, hlog⟩ := hb B.card hsize
  exact ⟨B, hBA, hM, hsum.trans (mul_le_mul_of_nonneg_left hlog (by positivity))⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R3_H2_R1_H1_R1
