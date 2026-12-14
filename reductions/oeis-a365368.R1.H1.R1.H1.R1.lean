import OMAReductions.R_oeis_a365368_R1_H1_R1
import Mathlib

/-!
# A365368, step `oeis-a365368.R1.H1.R1.H1`: split by stopping time modulo `3^8`
Write `n = 3^s q + r` with `s = 8`. For the map `g(c) = round(5 c / 3)` one has
`g(y + 3^s t) = g(y) + 5 * 3^{s-1} t`, so for `j` small enough, `3` divides `g^j(n)`
exactly when it divides `g^j(r)`. Then `orb n (j+1)` is an integer above `n`, since
`orb n (j+1) = (5/3) * g^j(n)`.

* `H1`: the 65 lifts modulo `6561` of the class `5` with some
  `g^j(r)` divisible by `3` for `j < 8`;
* `H2`: the remaining 16 lifts (the open core).
-/
-- Credit: @EtienneLefranc

namespace OMA.R_oeis_a365368_R1_H1_R1_H1_R1

open OMA.S_oeis_a365368

/-- Lifts with a uniform settlement at modulus 6561. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n % 81 = 5 →
    n % 6561 ∈ ({86, 167, 248, 329, 410, 491, 572, 653,
      815, 896, 977, 1139, 1220, 1301, 1382, 1463,
      1625, 1787, 1868, 1949, 2030, 2111, 2192, 2354,
      2516, 2597, 2678, 2759, 2840, 3002, 3083, 3164,
      3326, 3407, 3488, 3569, 3650, 3731, 3812, 3893,
      4055, 4136, 4217, 4298, 4541, 4703, 4784, 4865,
      4946, 5027, 5108, 5189, 5270, 5351, 5432, 5513,
      5594, 5675, 5756, 5837, 5999, 6242, 6323, 6404,
      6485} : Finset ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ (n : ℤ) < m

/-- The remaining lifts. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n % 81 = 5 →
    n % 6561 ∉ ({86, 167, 248, 329, 410, 491, 572, 653,
      815, 896, 977, 1139, 1220, 1301, 1382, 1463,
      1625, 1787, 1868, 1949, 2030, 2111, 2192, 2354,
      2516, 2597, 2678, 2759, 2840, 3002, 3083, 3164,
      3326, 3407, 3488, 3569, 3650, 3731, 3812, 3893,
      4055, 4136, 4217, 4298, 4541, 4703, 4784, 4865,
      4946, 5027, 5108, 5189, 5270, 5351, 5432, 5513,
      5594, 5675, 5756, 5837, 5999, 6242, 6323, 6404,
      6485} : Finset ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ (n : ℤ) < m

set_option maxRecDepth 10000 in
theorem main : H1 → H2 → OMA.R_oeis_a365368_R1_H1_R1.H1 := by
  intro h1' h2'
  intro n hn h81
  by_cases c : n % 6561 ∈ ({86, 167, 248, 329, 410, 491, 572, 653,
      815, 896, 977, 1139, 1220, 1301, 1382, 1463,
      1625, 1787, 1868, 1949, 2030, 2111, 2192, 2354,
      2516, 2597, 2678, 2759, 2840, 3002, 3083, 3164,
      3326, 3407, 3488, 3569, 3650, 3731, 3812, 3893,
      4055, 4136, 4217, 4298, 4541, 4703, 4784, 4865,
      4946, 5027, 5108, 5189, 5270, 5351, 5432, 5513,
      5594, 5675, 5756, 5837, 5999, 6242, 6323, 6404,
      6485} : Finset ℕ)
  · exact h1' n hn h81 c
  · exact h2' n hn h81 c

end OMA.R_oeis_a365368_R1_H1_R1_H1_R1
