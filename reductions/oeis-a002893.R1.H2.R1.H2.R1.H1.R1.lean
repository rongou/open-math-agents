import OMAReductions.R_oeis_a002893_R1_H2_R1_H2_R1

/-!
# Splitting the leftover degrees from 101 to 300

The leftover degrees from 101 to 300 of Sun's irreducibility conjecture for A002893 are split
by size. H1 keeps the degrees from 101 to 150, where every remaining degree except 122 has an
auxiliary prime p at most 4096 modulo which the monic reciprocal polynomial is irreducible
(so the merged mod-p Rabin certificate checker of proofs/oeis-a002893.R1.H2.R1.H1.lean applies
unchanged), and 122 = 2 * 61 is already excluded by the double-prime-power hypothesis.
H2 is the rest, degrees 151 to 300. Both keep the exclusion hypotheses of the parent verbatim.
-/

namespace OMA.R_oeis_a002893_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a002893

/-- Leftover degrees from 101 to 150. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 150 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) → ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
      n ≠ 2 * p ^ (r + 1)) →
    n ∉ [111, 123, 201, 213, 219, 237] →
    Irreducible (g n)

/-- Leftover degrees from 151 to 300. -/
def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) → ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
      n ≠ 2 * p ^ (r + 1)) →
    n ∉ [111, 123, 201, 213, 219, 237] →
    Irreducible (g n)

theorem main : H1 → H2 → OMA.R_oeis_a002893_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi hpp hx hc
  by_cases c : n ≤ 150
  · exact h1 n hlo c hpp hx hc
  · exact h2 n (by omega) hhi hpp hx hc

end OMA.R_oeis_a002893_R1_H2_R1_H2_R1_H1_R1
