import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1 of step oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3
-- Credit: @chinwas

/-!
# Odd harmonic `p^a q^b r` with `12 ≤ b ≤ 15` and `b ≤ a`, one exponent at a time

The parent step `oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3` says that no odd `n = p^a q^b r`, with distinct
primes `p, q, r`, `12 ≤ b ≤ 15` and `b ≤ a`, is harmonic (Ore: `σ(n) ∣ n τ(n)`). This reduction
splits it by the value of `b`:

* `H1`: `b = 12`, that is, `n = p^a q¹² r` with `a ≥ 12`;
* `H2`: `b = 13`, that is, `n = p^a q¹³ r` with `a ≥ 13`;
* `H3`: `b = 14`, that is, `n = p^a q¹⁴ r` with `a ≥ 14`;
* `H4`: `b = 15`, that is, `n = p^a q¹⁵ r` with `a ≥ 15`.

`main` is a case split on `b`. In each case `σ(q^b)` is an explicit polynomial in `q` and
`τ(n) = 2 (a + 1)(b + 1)`, and the condition `σ(n) ∣ n τ(n)` leaves a finite computation.
-/

namespace OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-- No odd `p^a q¹² r`, with distinct primes `p, q, r` and `a ≥ 12`, is harmonic. -/
def H1 : Prop :=
  ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 12 ≤ a →
    Odd (p ^ a * q ^ 12 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 12 * r)

/-- No odd `p^a q¹³ r`, with distinct primes `p, q, r` and `a ≥ 13`, is harmonic. -/
def H2 : Prop :=
  ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 13 ≤ a →
    Odd (p ^ a * q ^ 13 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 13 * r)

/-- No odd `p^a q¹⁴ r`, with distinct primes `p, q, r` and `a ≥ 14`, is harmonic. -/
def H3 : Prop :=
  ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 14 ≤ a →
    Odd (p ^ a * q ^ 14 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 14 * r)

/-- No odd `p^a q¹⁵ r`, with distinct primes `p, q, r` and `a ≥ 15`, is harmonic. -/
def H4 : Prop :=
  ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 15 ≤ a →
    Odd (p ^ a * q ^ 15 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 15 * r)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 p q r a b hp hq hr hpq hpr hqr hb1 hb2 hba hodd hn
  interval_cases b
  · exact h1 p q r a hp hq hr hpq hpr hqr hba hodd hn
  · exact h2 p q r a hp hq hr hpq hpr hqr hba hodd hn
  · exact h3 p q r a hp hq hr hpq hpr hqr hba hodd hn
  · exact h4 p q r a hp hq hr hpq hpr hqr hba hodd hn

end OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
