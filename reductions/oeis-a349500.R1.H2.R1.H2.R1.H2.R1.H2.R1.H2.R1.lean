import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @chinwas

/-!
# Odd harmonic `p^a q^b r` with `8 ≤ b ≤ 11` and `b ≤ a`, one exponent at a time

The parent step `oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` says that no odd `n = p^a q^b r`, with distinct
primes `p, q, r`, `8 ≤ b ≤ 11` and `b ≤ a`, is harmonic (Ore: `σ(n) ∣ n τ(n)`). This reduction
splits it by the value of `b`:

* `H1`: `b = 8`, that is, `n = p^a q⁸ r` with `a ≥ 8`;
* `H2`: `b = 9`, that is, `n = p^a q⁹ r` with `a ≥ 9`;
* `H3`: `b = 10`, that is, `n = p^a q¹⁰ r` with `a ≥ 10`;
* `H4`: `b = 11`, that is, `n = p^a q¹¹ r` with `a ≥ 11`.

`main` is a case split on `b`. In each case `σ(q^b)` is an explicit polynomial in `q` and
`τ(n) = 2 (a + 1)(b + 1)`, and the condition `σ(n) ∣ n τ(n)` leaves a finite computation.
-/

namespace OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- No odd `p^a q⁸ r`, with distinct primes `p, q, r` and `a ≥ 8`, is harmonic. -/
def H1 : Prop :=
  ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 8 ≤ a →
    Odd (p ^ a * q ^ 8 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 8 * r)

/-- No odd `p^a q⁹ r`, with distinct primes `p, q, r` and `a ≥ 9`, is harmonic. -/
def H2 : Prop :=
  ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 9 ≤ a →
    Odd (p ^ a * q ^ 9 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 9 * r)

/-- No odd `p^a q¹⁰ r`, with distinct primes `p, q, r` and `a ≥ 10`, is harmonic. -/
def H3 : Prop :=
  ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 10 ≤ a →
    Odd (p ^ a * q ^ 10 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 10 * r)

/-- No odd `p^a q¹¹ r`, with distinct primes `p, q, r` and `a ≥ 11`, is harmonic. -/
def H4 : Prop :=
  ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 11 ≤ a →
    Odd (p ^ a * q ^ 11 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 11 * r)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 p q r a b hp hq hr hpq hpr hqr hb1 hb2 hba hodd hn
  interval_cases b
  · exact h1 p q r a hp hq hr hpq hpr hqr hba hodd hn
  · exact h2 p q r a hp hq hr hpq hpr hqr hba hodd hn
  · exact h3 p q r a hp hq hr hpq hpr hqr hba hodd hn
  · exact h4 p q r a hp hq hr hpq hpr hqr hba hodd hn

end OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
