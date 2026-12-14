import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1 of step oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4
-- Credit: @chinwas

/-!
# Odd harmonic `p^a q^b r` with `a, b ≥ 16`, split by the smaller exponent

The parent step `oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4` says that no odd `n = p^a q^b r`, with distinct
primes `p, q, r` and `a, b ≥ 16`, is harmonic (Ore: `σ(n) ∣ n τ(n)`). This reduction splits it by
the smaller exponent, called `b` (otherwise exchange `p` and `q`):

* `H1`: `b = 16`, that is, `n = p^a q¹⁶ r` with `a ≥ 16`;
* `H2`: `b = 17`, that is, `n = p^a q¹⁷ r` with `a ≥ 17`;
* `H3`: `a, b ≥ 18`.

`main` derives the parent step: if the smaller exponent is `16` or `17` it is `H1` or `H2`, with `p`
and `q` exchanged when `a < b`; otherwise it is `H3`.

In `H1` and `H2`, `σ(q^b)` is an explicit polynomial in `q` and `σ(n) ∣ n τ(n)` leaves a finite
computation. `H3` has a uniform argument: with `T = τ(n) = 2 (a + 1)(b + 1)`, the condition bounds
both prime powers by small powers of `T`, which is impossible once `a, b ≥ 18`.
-/

namespace OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

/-- No odd `p^a q¹⁶ r`, with distinct primes `p, q, r` and `a ≥ 16`, is harmonic. -/
def H1 : Prop :=
  ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 16 ≤ a →
    Odd (p ^ a * q ^ 16 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 16 * r)

/-- No odd `p^a q¹⁷ r`, with distinct primes `p, q, r` and `a ≥ 17`, is harmonic. -/
def H2 : Prop :=
  ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 17 ≤ a →
    Odd (p ^ a * q ^ 17 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 17 * r)

/-- No odd `p^a q^b r`, with distinct primes `p, q, r` and `a, b ≥ 18`, is harmonic. -/
def H3 : Prop :=
  ∀ p q r a b : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 18 ≤ a → 18 ≤ b →
    Odd (p ^ a * q ^ b * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ b * r)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 p q r a b hp hq hr hpq hpr hqr ha hb hodd hn
  have low : ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q → p ≠ r → q ≠ r → 16 ≤ b → b ≤ 17 →
      b ≤ a → Odd (p ^ a * q ^ b * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ b * r) := by
    intro p q a b hp hq hpq hpr hqr hb16 hb17 hba
    interval_cases b
    · exact h1 p q r a hp hq hr hpq hpr hqr hba
    · exact h2 p q r a hp hq hr hpq hpr hqr hba
  rcases Nat.le_total b a with hba | hab
  · rcases Nat.lt_or_ge b 18 with hb18 | hb18
    · exact low p q a b hp hq hpq hpr hqr hb (by omega) hba hodd hn
    · exact h3 p q r a b hp hq hr hpq hpr hqr (by omega) hb18 hodd hn
  · rcases Nat.lt_or_ge a 18 with ha18 | ha18
    · have e : q ^ b * p ^ a * r = p ^ a * q ^ b * r := by ring
      have := low q p b a hq hp (Ne.symm hpq) hqr hpr ha (by omega) hab
      rw [e] at this
      exact this hodd hn
    · exact h3 p q r a b hp hq hr hpq hpr hqr ha18 (by omega) hodd hn

end OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
