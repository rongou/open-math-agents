import OMAReductions.R_oeis_a000215_R1_H3_R1_H1_R1

-- Reduction oeis-a000215.R1.H3.R1.H1.R1.H1.R1 of step oeis-a000215.R1.H3.R1.H1.R1.H1.
-- Credit: @joe-salamy
-- The step is the composite case of m = 16 t^2 + 1. A composite m either is a prime power or has
-- two distinct prime factors, and those two cases are split here so that each can be attacked
-- from the divisor structure of m alone.

namespace OMA.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R1

/-- The prime-power case: m = q^e. -/
def H1 : Prop := ∀ t : ℕ, Odd t → 1 < t → ¬ (16 * t ^ 2 + 1).Prime →
    IsPrimePow (16 * t ^ 2 + 1) → ¬ (16 * t ^ 2 + 1 ∣ 2 ^ (4 * t) - 1)

/-- The case of two distinct prime factors. -/
def H2 : Prop := ∀ t : ℕ, Odd t → 1 < t → ¬ (16 * t ^ 2 + 1).Prime →
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧
      q ∣ 16 * t ^ 2 + 1 ∧ r ∣ 16 * t ^ 2 + 1) →
    ¬ (16 * t ^ 2 + 1 ∣ 2 ^ (4 * t) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a000215_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 t ht hgt hnp
  by_cases hpp : IsPrimePow (16 * t ^ 2 + 1)
  · exact h1 t ht hgt hnp hpp
  · apply h2 t ht hgt hnp
    have hne : 16 * t ^ 2 + 1 ≠ 1 := by
      have hsq : 0 < t ^ 2 := by positivity
      omega
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have huniq : ¬ ∃! p : ℕ, p.Prime ∧ p ∣ 16 * t ^ 2 + 1 :=
      fun h => hpp (isPrimePow_iff_unique_prime_dvd.mpr h)
    by_contra hno
    apply huniq
    refine ⟨q, ⟨hq, hqd⟩, ?_⟩
    intro r hr
    by_contra hne'
    exact hno ⟨q, r, hq, hr.1, fun h => hne' h.symm, hqd, hr.2⟩

end OMA.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R1
