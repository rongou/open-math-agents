import OMAReductions.R_oeis_a365368_R1_H1_R1
import Mathlib

/-!
# A365368, step `oeis-a365368.R1.H1.R1.H2`: split by stopping time modulo `3^8`
Write `n = 3^s q + r` with `s = 8`. For the map `g(c) = round(5 c / 3)` one has
`g(y + 3^s t) = g(y) + 5 * 3^{s-1} t`, so for `j` small enough, `3` divides `g^j(n)`
exactly when it divides `g^j(r)`. Then `orb n (j+1)` is an integer above `n`, since
`orb n (j+1) = (5/3) * g^j(n)`.

* `H1`: the 65 lifts modulo `6561` of the class `8` with some
  `g^j(r)` divisible by `3` for `j < 8`;
* `H2`: the remaining 16 lifts (the open core).
-/
-- Credit: @EtienneLefranc

namespace OMA.R_oeis_a365368_R1_H1_R1_H2_R1

open OMA.S_oeis_a365368

/-- Lifts with a uniform settlement at modulus 6561. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n % 81 = 8 →
    n % 6561 ∈ ({89, 170, 251, 332, 413, 575, 737, 818,
      899, 980, 1061, 1142, 1304, 1466, 1547, 1628,
      1709, 1790, 1952, 2033, 2114, 2276, 2357, 2438,
      2519, 2600, 2681, 2762, 2843, 3005, 3086, 3167,
      3248, 3491, 3653, 3734, 3815, 3896, 3977, 4058,
      4139, 4220, 4301, 4382, 4463, 4544, 4625, 4706,
      4787, 4949, 5192, 5273, 5354, 5435, 5597, 5678,
      5759, 5840, 5921, 6002, 6083, 6164, 6326, 6407,
      6488} : Finset ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ (n : ℤ) < m

/-- The remaining lifts. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n % 81 = 8 →
    n % 6561 ∉ ({89, 170, 251, 332, 413, 575, 737, 818,
      899, 980, 1061, 1142, 1304, 1466, 1547, 1628,
      1709, 1790, 1952, 2033, 2114, 2276, 2357, 2438,
      2519, 2600, 2681, 2762, 2843, 3005, 3086, 3167,
      3248, 3491, 3653, 3734, 3815, 3896, 3977, 4058,
      4139, 4220, 4301, 4382, 4463, 4544, 4625, 4706,
      4787, 4949, 5192, 5273, 5354, 5435, 5597, 5678,
      5759, 5840, 5921, 6002, 6083, 6164, 6326, 6407,
      6488} : Finset ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ (n : ℤ) < m

set_option maxRecDepth 10000 in
theorem main : H1 → H2 → OMA.R_oeis_a365368_R1_H1_R1.H2 := by
  intro h1' h2'
  intro n hn h81
  by_cases c : n % 6561 ∈ ({89, 170, 251, 332, 413, 575, 737, 818,
      899, 980, 1061, 1142, 1304, 1466, 1547, 1628,
      1709, 1790, 1952, 2033, 2114, 2276, 2357, 2438,
      2519, 2600, 2681, 2762, 2843, 3005, 3086, 3167,
      3248, 3491, 3653, 3734, 3815, 3896, 3977, 4058,
      4139, 4220, 4301, 4382, 4463, 4544, 4625, 4706,
      4787, 4949, 5192, 5273, 5354, 5435, 5597, 5678,
      5759, 5840, 5921, 6002, 6083, 6164, 6326, 6407,
      6488} : Finset ℕ)
  · exact h1' n hn h81 c
  · exact h2' n hn h81 c

end OMA.R_oeis_a365368_R1_H1_R1_H2_R1
