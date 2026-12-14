import OMAReductions.R_oeis_a320574_R1_H1_R2

-- Credit: @mathceo
/- Short-gap comparison boards cover the first range, with direct cycle
   enumeration at the smallest sizes. The intermediate certificates use
   exchange and repetition budgets; the last range uses interval estimates. -/
namespace OMA.R_oeis_a320574_R1_H1_R2_H1_R1
open OMA.S_oeis_a320574

def H1 : Prop := ∀ n : ℕ, 3 < n → n ≤ 130 →
  ∀ p : Equiv.Perm (Fin n), p⁻¹ = p →
    ∃ q : Equiv.Perm (Fin n), numD n p < numD n q

def H2 : Prop := ∀ n : ℕ, 130 < n → n ≤ 1095 →
  ∀ p : Equiv.Perm (Fin n), p⁻¹ = p →
    ∃ q : Equiv.Perm (Fin n), numD n p < numD n q

def H3 : Prop := ∀ n : ℕ, 1095 < n → n ≤ 960000000000 →
  ∀ p : Equiv.Perm (Fin n), p⁻¹ = p →
    ∃ q : Equiv.Perm (Fin n), numD n p < numD n q

theorem main : H1 → H2 → H3 → OMA.R_oeis_a320574_R1_H1_R2.H1 := by
  intro small middle large n lo hi
  by_cases first : n ≤ 130
  · exact small n lo first
  by_cases second : n ≤ 1095
  · exact middle n (by omega) second
  exact large n (by omega) hi

end OMA.R_oeis_a320574_R1_H1_R2_H1_R1
