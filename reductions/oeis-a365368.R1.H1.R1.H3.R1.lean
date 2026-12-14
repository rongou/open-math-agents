import OMAReductions.R_oeis_a365368_R1_H1_R1
import Mathlib

/-!
# A365368, step `oeis-a365368.R1.H1.R1.H3`: split by stopping time modulo `3^8`
Write `n = 3^s q + r` with `s = 8`. For the map `g(c) = round(5 c / 3)` one has
`g(y + 3^s t) = g(y) + 5 * 3^{s-1} t`, so for `j` small enough, `3` divides `g^j(n)`
exactly when it divides `g^j(r)`. Then `orb n (j+1)` is an integer above `n`, since
`orb n (j+1) = (5/3) * g^j(n)`.

* `H1`: the 65 lifts modulo `6561` of the class `10` with some
  `g^j(r)` divisible by `3` for `j < 8`;
* `H2`: the remaining 16 lifts (the open core).
-/
-- Credit: @EtienneLefranc

namespace OMA.R_oeis_a365368_R1_H1_R1_H3_R1

open OMA.S_oeis_a365368

/-- Lifts with a uniform settlement at modulus 6561. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n % 81 = 10 →
    n % 6561 ∈ ({10, 91, 172, 253, 334, 496, 577, 658,
      739, 982, 1144, 1225, 1306, 1387, 1468, 1549,
      1630, 1711, 1792, 1873, 1954, 2035, 2116, 2197,
      2278, 2440, 2683, 2764, 2845, 2926, 3088, 3169,
      3250, 3331, 3412, 3493, 3574, 3655, 3817, 3898,
      3979, 4141, 4222, 4303, 4384, 4465, 4627, 4789,
      4870, 4951, 5032, 5113, 5194, 5356, 5518, 5599,
      5680, 5761, 5842, 6004, 6085, 6166, 6328, 6409,
      6490} : Finset ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ (n : ℤ) < m

/-- The remaining lifts. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n % 81 = 10 →
    n % 6561 ∉ ({10, 91, 172, 253, 334, 496, 577, 658,
      739, 982, 1144, 1225, 1306, 1387, 1468, 1549,
      1630, 1711, 1792, 1873, 1954, 2035, 2116, 2197,
      2278, 2440, 2683, 2764, 2845, 2926, 3088, 3169,
      3250, 3331, 3412, 3493, 3574, 3655, 3817, 3898,
      3979, 4141, 4222, 4303, 4384, 4465, 4627, 4789,
      4870, 4951, 5032, 5113, 5194, 5356, 5518, 5599,
      5680, 5761, 5842, 6004, 6085, 6166, 6328, 6409,
      6490} : Finset ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ (n : ℤ) < m

set_option maxRecDepth 10000 in
theorem main : H1 → H2 → OMA.R_oeis_a365368_R1_H1_R1.H3 := by
  intro h1' h2'
  intro n hn h81
  by_cases c : n % 6561 ∈ ({10, 91, 172, 253, 334, 496, 577, 658,
      739, 982, 1144, 1225, 1306, 1387, 1468, 1549,
      1630, 1711, 1792, 1873, 1954, 2035, 2116, 2197,
      2278, 2440, 2683, 2764, 2845, 2926, 3088, 3169,
      3250, 3331, 3412, 3493, 3574, 3655, 3817, 3898,
      3979, 4141, 4222, 4303, 4384, 4465, 4627, 4789,
      4870, 4951, 5032, 5113, 5194, 5356, 5518, 5599,
      5680, 5761, 5842, 6004, 6085, 6166, 6328, 6409,
      6490} : Finset ℕ)
  · exact h1' n hn h81 c
  · exact h2' n hn h81 c

end OMA.R_oeis_a365368_R1_H1_R1_H3_R1
