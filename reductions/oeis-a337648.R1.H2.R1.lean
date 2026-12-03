import OMAReductions.R_oeis_a337648_R1

namespace OMA.R_oeis_a337648_R1_H2_R1

open OMA.S_oeis_a337648

/-- Each odd prime has a first occurrence after the two initial terms. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ i, 3 ≤ i ∧ p ∣ A336957 i ∧
    ∀ j, 1 ≤ j → j < i → ¬ p ∣ A336957 j

/-- At a prime debut the cofactor is prime and is at most every prime available
from the predecessor but absent two terms back (the greedy candidate bound). -/
def H2 : Prop :=
  ∀ p i : ℕ, p.Prime → 3 ≤ i → p ∣ A336957 i →
    (∀ j, 1 ≤ j → j < i → ¬ p ∣ A336957 j) →
    ∃ b : ℕ, b.Prime ∧ A336957 i = b * p ∧
      ∀ r : ℕ, r.Prime → r ∣ A336957 (i - 1) → ¬ r ∣ A336957 (i - 2) → b ≤ r

/-- At debuts other than seven, the two preceding terms make a small prime available. -/
def H3 : Prop :=
  ∀ p i : ℕ, p.Prime → p ≠ 7 → 3 ≤ i → p ∣ A336957 i →
    (∀ j, 1 ≤ j → j < i → ¬ p ∣ A336957 j) →
    ∃ r : ℕ, r.Prime ∧ r ≤ 3 ∧ r ∣ A336957 (i - 1) ∧ ¬ r ∣ A336957 (i - 2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a337648_R1.H2 := by
  intro occurs cofactor available p hp hodd
  by_cases hseven : p = 7
  · exact Or.inr (Or.inr hseven)
  obtain ⟨i, hi, hd, first⟩ := occurs p hp hodd
  obtain ⟨b, hb, hterm, bound⟩ := cofactor p i hp hi hd first
  obtain ⟨r, hr, hsmall, hprev, hlag⟩ := available p i hp hseven hi hd first
  have hle := (bound r hr hprev hlag).trans hsmall
  have hge := hb.two_le
  have cases : b = 2 ∨ b = 3 := by omega
  rcases cases with rfl | rfl
  · exact Or.inl ⟨hp, hodd, i, by omega, hd, hterm, first⟩
  · exact Or.inr (Or.inl ⟨hp, i, hi, hd, hterm, fun j hj => first j (by omega)⟩)

end OMA.R_oeis_a337648_R1_H2_R1
