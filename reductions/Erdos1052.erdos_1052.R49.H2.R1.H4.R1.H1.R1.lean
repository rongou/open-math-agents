import OMAReductions.R_Erdos1052_erdos_1052_R49_H2_R1_H4_R1

-- Reduction Erdos1052.erdos_1052.R49.H2.R1.H4.R1.H1.R1 of step
-- Erdos1052.erdos_1052.R49.H2.R1.H4.R1.H1
-- Credit: @steven-khimba

/-
# Separate the exceptional repeated prime five

The exponent-two branch has a much larger certificate at the repeated prime
`z = 5` than at the other surviving repeated primes.  We therefore split the
finite set according to whether its unique repeated odd prime is five.  Both
hypotheses retain the complete unitary-perfect-number conditions from the
parent step.
-/

namespace OMA.R_Erdos1052_erdos_1052_R49_H2_R1_H4_R1_H1_R1

/-- Finiteness when the unique repeated odd prime is five and has exponent two. -/
def H1 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
    ∃ z : ℕ, z < 1269 ∧
      (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) ∧
      n.factorization z = 2 ∧ z = 5}.Finite

/-- Finiteness when the unique repeated odd prime is not five and has exponent two. -/
def H2 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
    ∃ z : ℕ, z < 1269 ∧
      (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) ∧
      n.factorization z = 2 ∧ z ≠ 5}.Finite

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R49_H2_R1_H4_R1.H1 := by
  intro h5 hne5
  refine (h5.union hne5).subset ?_
  rintro n ⟨hn, z, hzlt, honly, hfactor⟩
  by_cases hz5 : z = 5
  · exact Or.inl ⟨hn, z, hzlt, honly, hfactor, hz5⟩
  · exact Or.inr ⟨hn, z, hzlt, honly, hfactor, hz5⟩

end OMA.R_Erdos1052_erdos_1052_R49_H2_R1_H4_R1_H1_R1
