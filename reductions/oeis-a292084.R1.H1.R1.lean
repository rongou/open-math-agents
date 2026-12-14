import OMAReductions.R_oeis_a292084_R1

-- Reduction oeis-a292084.R1.H1.R1 of step oeis-a292084.R1.H1
-- Credit: @EN1AK

/-!
The even case has two independent ingredients: existence of a prime pair,
and a bound on some such pair.  The second hypothesis is deliberately an
improvement statement for an arbitrary solution, so it does not assume the
existence hypothesis and remains meaningful on its own.
-/

namespace OMA.R_oeis_a292084_R1_H1_R1

/-- Qualitative existence of the prime pair, without a size bound on `q`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 0 →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧
    2 * p + 1 = (2 * n - 1) * q

/-- Every solution can be improved to one satisfying the required linear
bound on `q`; the new primes and the equation are part of the conclusion. -/
def H2 : Prop := ∀ n p q : ℕ, 1 < n → n % 2 = 0 →
  p.Prime → q.Prime → q % 4 = 1 → 2 * p + 1 = (2 * n - 1) * q →
  ∃ p' q' : ℕ, p'.Prime ∧ q'.Prime ∧ q' % 4 = 1 ∧ q' ≤ 4 * n - 3 ∧
    2 * p' + 1 = (2 * n - 1) * q'

theorem main : H1 → H2 → OMA.R_oeis_a292084_R1.H1 := by
  intro hexistence hbounded n hn heven
  obtain ⟨p, q, hp, hq, hqmod, heq⟩ := hexistence n hn heven
  exact hbounded n p q hn heven hp hq hqmod heq

end OMA.R_oeis_a292084_R1_H1_R1
