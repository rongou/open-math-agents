import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @chinwas

/-!
# Odd harmonic `p^a q^b r` with `4 ≤ b ≤ 7` and `b ≤ a`, one exponent at a time

The parent step `oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` says that no odd `n = p^a q^b r`, with distinct
primes `p, q, r`, `4 ≤ b ≤ 7` and `b ≤ a`, is harmonic (Ore: `σ(n) ∣ n τ(n)`). This reduction
splits it by the value of `b`:

* `H1`: `b = 4`, that is, `n = p^a q⁴ r` with `a ≥ 4`;
* `H2`: `b = 5`, that is, `n = p^a q⁵ r` with `a ≥ 5`;
* `H3`: `b = 6`, that is, `n = p^a q⁶ r` with `a ≥ 6`;
* `H4`: `b = 7`, that is, `n = p^a q⁷ r` with `a ≥ 7`.

`main` is a case split on `b`. In each case `σ(q^b)` is an explicit polynomial in `q` and
`τ(n) = 2 (a + 1)(b + 1)`, and the condition `σ(n) ∣ n τ(n)` leaves a finite computation.
-/

namespace OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-- No odd `p^a q⁴ r`, with distinct primes `p, q, r` and `a ≥ 4`, is harmonic. -/
def H1 : Prop :=
  ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 4 ≤ a →
    Odd (p ^ a * q ^ 4 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 4 * r)

/-- No odd `p^a q⁵ r`, with distinct primes `p, q, r` and `a ≥ 5`, is harmonic. -/
def H2 : Prop :=
  ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 5 ≤ a →
    Odd (p ^ a * q ^ 5 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 5 * r)

/-- No odd `p^a q⁶ r`, with distinct primes `p, q, r` and `a ≥ 6`, is harmonic. -/
def H3 : Prop :=
  ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 6 ≤ a →
    Odd (p ^ a * q ^ 6 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 6 * r)

/-- No odd `p^a q⁷ r`, with distinct primes `p, q, r` and `a ≥ 7`, is harmonic. -/
def H4 : Prop :=
  ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 7 ≤ a →
    Odd (p ^ a * q ^ 7 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 7 * r)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 p q r a b hp hq hr hpq hpr hqr hb1 hb2 hba hodd hn
  interval_cases b
  · exact h1 p q r a hp hq hr hpq hpr hqr hba hodd hn
  · exact h2 p q r a hp hq hr hpq hpr hqr hba hodd hn
  · exact h3 p q r a hp hq hr hpq hpr hqr hba hodd hn
  · exact h4 p q r a hp hq hr hpq hpr hqr hba hodd hn

end OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
