import OMAReductions.R_oeis_a002893_R1_H2_R1

/-!
Splitting Barrucand irreducibility degrees 1001 to 10000 into 4 sub-bands.
-/

namespace OMA.R_oeis_a002893_R1_H2_R1_H3_R1

open OMA.S_oeis_a002893

/-- Degrees 1001 to 4000. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 4000 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) → Irreducible (g n)

/-- Degrees 4001 to 6000. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n → n ≤ 6000 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) → Irreducible (g n)

/-- Degrees 6001 to 8000. -/
def H3 : Prop :=
  ∀ n : ℕ, 6000 < n → n ≤ 8000 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) → Irreducible (g n)

/-- Degrees 8001 to 10000. -/
def H4 : Prop :=
  ∀ n : ℕ, 8000 < n → n ≤ 10000 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) → Irreducible (g n)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002893_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n hlo hhi hpp
  by_cases c1 : n ≤ 4000
  · exact h1 n hlo c1 hpp
  by_cases c2 : n ≤ 6000
  · exact h2 n (by omega) c2 hpp
  by_cases c3 : n ≤ 8000
  · exact h3 n (by omega) c3 hpp
  exact h4 n (by omega) hhi hpp

end OMA.R_oeis_a002893_R1_H2_R1_H3_R1
