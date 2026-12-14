import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1
import Mathlib

-- Reduction oeis-a349500.R1.H2.R1.H2.R1.H2.R1 of step oeis-a349500.R1.H2.R1.H2.R1.H2
-- Credit: @chinwas

/-!
# Odd harmonic `p^a q^b r` with `a, b ≥ 3`, split by the smaller exponent

The parent step `oeis-a349500.R1.H2.R1.H2.R1.H2` says that no odd `n = p^a q^b r`, with distinct
primes `p, q, r` and `a, b ≥ 3`, is harmonic (Ore: `σ(n) ∣ n τ(n)`). This reduction splits it by
the exponents:

* `H1`: `n = p^a q³ r` with `a ≥ 3`;
* `H2`: `n = p^a q^b r` with `a, b ≥ 4`.

`main` derives the parent step. If `b = 3` this is `H1`; if `a = 3` and `b ≥ 4` it is `H1` with `p`
and `q` exchanged; otherwise it is `H2`.

In `H1` one prime is cubed, so `σ(q³) = (q + 1)(q² + 1)` and `τ(n) = 8(a + 1)`, and the condition
`σ(n) ∣ n τ(n)` leaves a finite computation. `H2` remains open.
-/

namespace OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1

/-- No odd `p^a q³ r`, with distinct primes `p, q, r` and `a ≥ 3`, is harmonic. -/
def H1 : Prop :=
  ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 3 ≤ a →
    Odd (p ^ a * q ^ 3 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 3 * r)

/-- No odd `p^a q^b r`, with distinct primes `p, q, r` and `a, b ≥ 4`, is harmonic. -/
def H2 : Prop :=
  ∀ p q r a b : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 4 ≤ a → 4 ≤ b →
    Odd (p ^ a * q ^ b * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ b * r)

theorem main : H1 → H2 → OMA.R_oeis_a349500_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p q r a b hp hq hr hpq hpr hqr ha hb hodd hn
  rcases Nat.lt_or_ge b 4 with hb4 | hb4
  · obtain rfl : b = 3 := by omega
    exact h1 p q r a hp hq hr hpq hpr hqr ha hodd hn
  · rcases Nat.lt_or_ge a 4 with ha4 | ha4
    · obtain rfl : a = 3 := by omega
      have e : q ^ b * p ^ 3 * r = p ^ 3 * q ^ b * r := by ring
      have := h1 q p r b hq hp hr (Ne.symm hpq) hqr hpr hb
      rw [e] at this
      exact this hodd hn
    · exact h2 p q r a b hp hq hr hpq hpr hqr ha4 hb4 hodd hn

end OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1
