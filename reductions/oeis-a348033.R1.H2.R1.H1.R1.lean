import OMAReductions.R_oeis_a348033_R1_H2_R1

-- Reduction oeis-a348033.R1.H2.R1.H1.R1 of step oeis-a348033.R1.H2.R1.H1
-- Credit: @EN1AK

namespace OMA.R_oeis_a348033_R1_H2_R1_H1_R1

open ArithmeticFunction

/-- The putative divisor-sum identity forces a near-square normal form.

Indeed, `v ^ 2 * sigma 1 (v ^ 2)` is odd while its divisor sum has
2-adic valuation one. Exactly one prime-power factor in the factorization
has divisor sum `2 mod 4`; its prime and exponent are both `1 mod 4`. -/
def H1 : Prop :=
  ∀ u v : ℕ, Odd u → Odd v →
    sigma 1 (v ^ 2 * sigma 1 (v ^ 2)) = 2 * u ^ 2 * v ^ 2 →
    ∃ q w : ℕ, q.Prime ∧ q % 4 = 1 ∧ sigma 1 (v ^ 2) = q * w ^ 2

/-- The remaining five-divisibility and abundance argument, with the parity normal form available. -/
def H2 : Prop :=
  ∀ u v : ℕ, 1 < u → Odd u → Odd v → Nat.Coprime u v →
    sigma 1 (u ^ 2) = v ^ 2 →
    ¬ Nat.Coprime (v ^ 2) (sigma 1 (v ^ 2)) →
    5 ∣ v → ¬ 3 ∣ u → ¬ 3 ∣ v → ¬ 35 ∣ v →
    (∀ a b : ℕ, a ∣ u ^ 2 → b ∣ v ^ 2 →
      sigma 1 a * (sigma 1 b) ^ 2 ≤ 2 * a * b ^ 2) →
    (∃ q w : ℕ, q.Prime ∧ q % 4 = 1 ∧ sigma 1 (v ^ 2) = q * w ^ 2) →
    sigma 1 (v ^ 2 * sigma 1 (v ^ 2)) = 2 * u ^ 2 * v ^ 2 → False

theorem main : H1 → H2 → OMA.R_oeis_a348033_R1_H2_R1.H1 := by
  intro parity remaining u v hu huo hvo hcop hs hshared h5 h3u h3v h35 hbound heq
  exact remaining u v hu huo hvo hcop hs hshared h5 h3u h3v h35 hbound
    (parity u v huo hvo heq) heq

end OMA.R_oeis_a348033_R1_H2_R1_H1_R1
