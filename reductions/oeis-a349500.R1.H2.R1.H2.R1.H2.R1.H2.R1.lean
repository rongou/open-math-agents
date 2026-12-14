import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @chinwas

/-!
# Odd harmonic `p^a q^b r` with `a, b ≥ 4`, split by the smaller exponent into four ranges

The parent step `oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2` says that no odd `n = p^a q^b r`, with distinct
primes `p, q, r` and `a, b ≥ 4`, is harmonic (Ore: `σ(n) ∣ n τ(n)`). This reduction splits it by
the smaller exponent, called `b` (otherwise exchange `p` and `q`):

* `H1`: `4 ≤ b ≤ 7` and `b ≤ a`;
* `H2`: `8 ≤ b ≤ 11` and `b ≤ a`;
* `H3`: `12 ≤ b ≤ 15` and `b ≤ a`;
* `H4`: `a, b ≥ 16`.

`main` derives the parent step: if the smaller exponent is at most `15` it lies in one of the first
three ranges, with `p` and `q` exchanged when `a < b`; otherwise both exponents are at least `16`.

Each of `H1`, `H2`, `H3` splits further into one case per value of `b`, where `σ(q^b)` and
`τ(n) = 2 (a + 1)(b + 1)` are explicit and `σ(n) ∣ n τ(n)` leaves a finite computation; `H4` splits
into `b = 16`, `b = 17` and `a, b ≥ 18`.
-/

namespace OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- No odd `p^a q^b r`, with distinct primes `p, q, r`, `4 ≤ b ≤ 7` and `b ≤ a`, is harmonic. -/
def H1 : Prop :=
  ∀ p q r a b : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 4 ≤ b → b ≤ 7 →
    b ≤ a → Odd (p ^ a * q ^ b * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ b * r)

/-- No odd `p^a q^b r`, with distinct primes `p, q, r`, `8 ≤ b ≤ 11` and `b ≤ a`, is harmonic. -/
def H2 : Prop :=
  ∀ p q r a b : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 8 ≤ b → b ≤ 11 →
    b ≤ a → Odd (p ^ a * q ^ b * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ b * r)

/-- No odd `p^a q^b r`, with distinct primes `p, q, r`, `12 ≤ b ≤ 15` and `b ≤ a`, is harmonic. -/
def H3 : Prop :=
  ∀ p q r a b : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 12 ≤ b → b ≤ 15 →
    b ≤ a → Odd (p ^ a * q ^ b * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ b * r)

/-- No odd `p^a q^b r`, with distinct primes `p, q, r` and `a, b ≥ 16`, is harmonic. -/
def H4 : Prop :=
  ∀ p q r a b : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 16 ≤ a → 16 ≤ b →
    Odd (p ^ a * q ^ b * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ b * r)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 p q r a b hp hq hr hpq hpr hqr ha hb hodd hn
  have low : ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q → p ≠ r → q ≠ r → 4 ≤ b → b ≤ 15 →
      b ≤ a → Odd (p ^ a * q ^ b * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ b * r) := by
    intro p q a b hp hq hpq hpr hqr hb4 hb15 hba
    rcases Nat.lt_or_ge b 8 with h8 | h8
    · exact h1 p q r a b hp hq hr hpq hpr hqr hb4 (by omega) hba
    · rcases Nat.lt_or_ge b 12 with h12 | h12
      · exact h2 p q r a b hp hq hr hpq hpr hqr h8 (by omega) hba
      · exact h3 p q r a b hp hq hr hpq hpr hqr h12 hb15 hba
  rcases Nat.le_total b a with hba | hab
  · rcases Nat.lt_or_ge b 16 with hb16 | hb16
    · exact low p q a b hp hq hpq hpr hqr hb (by omega) hba hodd hn
    · exact h4 p q r a b hp hq hr hpq hpr hqr (by omega) hb16 hodd hn
  · rcases Nat.lt_or_ge a 16 with ha16 | ha16
    · have e : q ^ b * p ^ a * r = p ^ a * q ^ b * r := by ring
      have := low q p b a hq hp (Ne.symm hpq) hqr hpr ha (by omega) hab
      rw [e] at this
      exact this hodd hn
    · exact h4 p q r a b hp hq hr hpq hpr hqr ha16 (by omega) hodd hn

end OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1
