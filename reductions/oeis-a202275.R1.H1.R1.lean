import OMAReductions.R_oeis_a202275_R1

/-!
# Reduction oeis-a202275.R1.H1.R1: k-band split of the sigma grid

The parent asks for the strict grid inequality
`inputs.card + (inputs.image (sigma 1)).card < b * 2^k`
at every endpoint `u = min 299999999 ((b+1) * 2^k - 1)`, for
`4 <= k <= 22` and `64 <= b < 128` with `b * 2^k < 300000000`.
The exponent range splits into four bands: H1 is `4 <= k <= 8`,
H2 is `9 <= k <= 13`, H3 is `14 <= k <= 18`, and H4 is `19 <= k <= 22`.
The lowest band is the range already reached by the checked-prefix
sigma certificates (kernel-verified prefix tables cover the small
bands); each band is a finite grid of at most 320 endpoints.
-/

-- Credit: @dreadloop

namespace OMA.R_oeis_a202275_R1_H1_R1

/-- Grid endpoints in the lowest exponent band `4 <= k <= 8`. -/
def H1 : Prop :=
  ∀ k b : ℕ, 4 ≤ k → k ≤ 8 → 64 ≤ b → b < 128 → b * 2 ^ k < 300000000 →
    let u := min 299999999 ((b + 1) * 2 ^ k - 1)
    let inputs := (Finset.Icc 1 u).filter fun j => ArithmeticFunction.sigma 1 j ≤ u
    inputs.card + (inputs.image (ArithmeticFunction.sigma 1)).card < b * 2 ^ k

/-- Grid endpoints in the exponent band `9 <= k <= 13`. -/
def H2 : Prop :=
  ∀ k b : ℕ, 9 ≤ k → k ≤ 13 → 64 ≤ b → b < 128 → b * 2 ^ k < 300000000 →
    let u := min 299999999 ((b + 1) * 2 ^ k - 1)
    let inputs := (Finset.Icc 1 u).filter fun j => ArithmeticFunction.sigma 1 j ≤ u
    inputs.card + (inputs.image (ArithmeticFunction.sigma 1)).card < b * 2 ^ k

/-- Grid endpoints in the exponent band `14 <= k <= 18`. -/
def H3 : Prop :=
  ∀ k b : ℕ, 14 ≤ k → k ≤ 18 → 64 ≤ b → b < 128 → b * 2 ^ k < 300000000 →
    let u := min 299999999 ((b + 1) * 2 ^ k - 1)
    let inputs := (Finset.Icc 1 u).filter fun j => ArithmeticFunction.sigma 1 j ≤ u
    inputs.card + (inputs.image (ArithmeticFunction.sigma 1)).card < b * 2 ^ k

/-- Grid endpoints in the highest exponent band `19 <= k <= 22`. -/
def H4 : Prop :=
  ∀ k b : ℕ, 19 ≤ k → k ≤ 22 → 64 ≤ b → b < 128 → b * 2 ^ k < 300000000 →
    let u := min 299999999 ((b + 1) * 2 ^ k - 1)
    let inputs := (Finset.Icc 1 u).filter fun j => ArithmeticFunction.sigma 1 j ≤ u
    inputs.card + (inputs.image (ArithmeticFunction.sigma 1)).card < b * 2 ^ k

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a202275_R1.H1 := by
  intro h1 h2 h3 h4 k b hklo hkhi hb1 hb2 hlt
  by_cases hc1 : k ≤ 8
  · exact h1 k b hklo hc1 hb1 hb2 hlt
  · by_cases hc2 : k ≤ 13
    · exact h2 k b (by omega) hc2 hb1 hb2 hlt
    · by_cases hc3 : k ≤ 18
      · exact h3 k b (by omega) hc3 hb1 hb2 hlt
      · exact h4 k b (by omega) hkhi hb1 hb2 hlt

end OMA.R_oeis_a202275_R1_H1_R1
